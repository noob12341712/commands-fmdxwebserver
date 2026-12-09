#!/usr/bin/env python3
"""
rtl_xdrd.py - RTL-SDR FM tuner with an xdrd-compatible TCP server.

Lets FM-DX Webserver (or xdr-gtk) use an RTL-SDR dongle as if it were an
XDR-style tuner.  The program:

  * reads IQ from an RTL-SDR (pyrtlsdr),
  * does wideband FM demodulation, stereo decoding, de-emphasis,
  * decodes RDS (PI + raw group data in XDR 'P' / 'R' format),
  * plays audio to a sound device (point FM-DX Webserver at that device,
    e.g. a virtual cable / ALSA loopback / PulseAudio monitor),
  * speaks the xdrd protocol on TCP port 7373 (salt + SHA1 password login,
    T/x/X/Y/D/B/W/F/... commands, S/P/R output lines).

Dependencies:  pip install numpy scipy pyrtlsdr sounddevice
               (plus the librtlsdr native library)

Usage examples:
    python3 rtl_xdrd.py --list-audio
    python3 rtl_xdrd.py --audio-device "CABLE Input" --password secret
    python3 rtl_xdrd.py --gain 30 --host 0.0.0.0 --port 7373
"""
import argparse
import hashlib
import ipaddress
import queue
import secrets
import socket
import string
import sys
import threading
import time

import numpy as np
from scipy import signal
from scipy.interpolate import PchipInterpolator

# ----------------------------------------------------------------------------
# Constants
# ----------------------------------------------------------------------------
FS_IQ = 1_536_000            # RTL-SDR sample rate
DEC1, DEC2 = 4, 2            # IQ decimation: 1.536M -> 384k -> 192k
FS = FS_IQ // (DEC1 * DEC2)  # 192 kHz composite (MPX) rate
AUD_DEC = 4
FS_AUD = FS // AUD_DEC       # 48 kHz audio
BLOCK = 76_800               # IQ samples per block (50 ms), multiple of 512/8/192
LO_OFFSET = FS_IQ // 4       # tune 384 kHz high, shift back in software (avoids DC spike)
RDS_DEC = 8
RDS_FS = FS // RDS_DEC       # 24 kHz
RDS_BAUD = 1187.5
# XDR filter index (F command) -> IF bandwidth in kHz (standard XDR/TEF list).
# Anything above ~230 kHz is limited by this program's front-end filter.
FILTERS_KHZ = [56, 64, 72, 84, 97, 114, 133, 151, 168, 184, 200, 217, 236, 254, 287, 311]
DEFAULT_FILTER = 10  # 200 kHz
MAX_CLIENTS = 32
MAX_COMMAND_LINE = 1024
# Tuner gain steps (dB) used for the UI until the dongle is open and reports its real list.
# This is the standard R820T/R828D table; the real list replaces it as soon as the SDR opens.
DEFAULT_GAINS = [0.0, 0.9, 1.4, 2.7, 3.7, 7.7, 8.7, 12.5, 14.4, 15.7, 16.6, 19.7, 20.7, 22.9,
                 25.4, 28.0, 29.7, 32.8, 33.8, 36.4, 37.2, 38.6, 40.2, 42.1, 43.4, 43.9, 44.5,
                 48.0, 49.6]


def log(*a):
    print(time.strftime("%H:%M:%S"), *a, file=sys.stderr, flush=True)


# ----------------------------------------------------------------------------
# DSP helpers
# ----------------------------------------------------------------------------
class FirDecimator:
    """Streaming FIR + decimate using a polyphase upfirdn (block length must
    be a multiple of `decim`)."""

    def __init__(self, taps, decim):
        taps = np.asarray(taps, dtype=np.float64)
        pad = (-(len(taps) - 1)) % decim
        self.h = np.concatenate([taps, np.zeros(pad)])
        self.decim = decim
        self.T = len(self.h) - 1
        self.tail = None

    def process(self, x):
        L = len(x)
        assert L % self.decim == 0
        if self.tail is None:
            self.tail = np.zeros(self.T, dtype=x.dtype)
        xe = np.concatenate([self.tail, x])
        y = signal.upfirdn(self.h, xe, 1, self.decim)
        k = self.T // self.decim
        self.tail = xe[len(xe) - self.T:] if self.T else xe[:0]
        return y[k:k + L // self.decim]


def syndrome(word26):
    """RDS CRC-10 remainder of a 26-bit word (g = x^10+x^8+x^7+x^5+x^4+x^3+1).
    For a valid block this equals the block's offset word."""
    reg = 0
    for i in range(25, -1, -1):
        reg = (reg << 1) | ((word26 >> i) & 1)
        if reg & 0x400:
            reg ^= 0x5B9
    return reg


# offset words -> block index (A=0, B=1, C=2, C'=2, D=3)
OFFSETS = {0x0FC: 0, 0x198: 1, 0x168: 2, 0x350: 2, 0x1B4: 3}
# block index -> acceptable offset words
OFFSETS_FOR = {0: (0x0FC,), 1: (0x198,), 2: (0x168, 0x350), 3: (0x1B4,)}


def _burst_table():
    """syndrome of a 1- or 2-bit adjacent error burst -> 26-bit error mask.
    Syndromes are linear, so syndrome(received) ^ offset == syndrome(error)."""
    tbl = {}
    for width in (1, 2):  # singles first so they win any collision
        for pos in range(26 - width + 1):
            e = ((1 << width) - 1) << pos
            tbl.setdefault(syndrome(e), e)
    return tbl


BURST = _burst_table()


class RdsDecoder:
    """Takes a real, roughly-BPSK baseband at 24 kHz, recovers symbol timing,
    differentially decodes, finds block sync and emits XDR 'P'/'R' lines."""

    T = RDS_FS / RDS_BAUD  # samples per bit (~20.21)

    def __init__(self, emit, fec=True):
        self.emit = emit
        self.fec = fec
        self.reset()

    def reset(self):
        self.buf = np.zeros(0)
        self.dl = self.T / 8.0
        self.t = self.dl + 1.0
        self.prev_sym = 0
        self.reg = 0
        self.bitpos = 0
        self.synced = False
        self.last_good = None
        self.since = 0
        self.expect = 0
        self.bad = 0
        self.group = {}

    # --- symbol timing + biphase integrate & dump -------------------------
    def feed(self, d):
        self.buf = np.concatenate((self.buf, d))
        buf = self.buf
        cs = np.concatenate(([0.0], np.cumsum(buf)))
        n = len(buf)
        T, dl = self.T, self.dl

        def integ(x):
            i = int(x)
            return cs[i] + (x - i) * buf[i]

        def sym(t):
            return 2 * integ(t + T / 2) - integ(t) - integ(t + T)

        while self.t + T + dl + 2 < n:
            t = self.t
            s = sym(t)
            se, sl = sym(t - dl), sym(t + dl)
            e = (abs(sl) - abs(se)) / (abs(sl) + abs(se) + 1e-12)
            self.t += T + 0.02 * e * T
            b = 1 if s > 0 else 0
            self._bit(b ^ self.prev_sym)  # differential decoding
            self.prev_sym = b
        keep = int(self.t - dl) - 1
        if keep > 0:
            self.buf = self.buf[keep:]
            self.t -= keep

    # --- block / group sync ---------------------------------------------
    def _bit(self, b):
        self.reg = ((self.reg << 1) | b) & 0x3FFFFFF
        self.bitpos += 1
        if self.bitpos < 26:
            return
        syn = syndrome(self.reg)
        idx = OFFSETS.get(syn)
        data = (self.reg >> 10) & 0xFFFF
        if not self.synced:
            if idx is not None:
                lg = self.last_good
                if lg and self.bitpos - lg[0] == 26 and (lg[1] + 1) % 4 == idx:
                    self.synced = True
                    self.bad = 0
                    self.since = 0
                    self.group = {}
                    self._block(lg[1], lg[2])
                    self._block(idx, data)
                    self.expect = (idx + 1) % 4
                else:
                    self.last_good = (self.bitpos, idx, data)
            return
        self.since += 1
        if self.since < 26:
            return
        self.since = 0
        err = 0
        if idx != self.expect:
            # try to repair a short burst error in the block we expect here
            err = None
            if self.fec:
                for off in OFFSETS_FOR[self.expect]:
                    e = BURST.get(syn ^ off)
                    if e is not None:
                        data = ((self.reg ^ e) >> 10) & 0xFFFF
                        idx, err = self.expect, 1
                        break
        if err is not None:
            self.bad = 0
            self._block(idx, data, err)
        else:
            self.bad += 1
            self.group = {}
            if self.bad >= 12:
                self.synced = False
                self.last_good = None
                return
        self.expect = (self.expect + 1) % 4

    def _block(self, idx, data, err=0):
        # err: 0 = clean, 1 = burst-corrected (same meaning as the XDR error
        # byte: bits 5-4 block B, 3-2 block C, 1-0 block D)
        if idx == 0:
            self.group = {}
            if err == 0:  # 'P' lines carry no error flag, so only trust clean blocks
                self.emit("P%04X" % data)
        elif idx == 1:
            self.group = {"B": data, "eB": err}
        elif idx == 2:
            if "B" in self.group:
                self.group["C"] = data
                self.group["eC"] = err
        elif idx == 3:
            g = self.group
            if "C" in g:
                self.emit("R%04X%04X%04X%02X" % (
                    g["B"], g["C"], data, (g["eB"] << 4) | (g["eC"] << 2) | err))
            self.group = {}


class Demod:
    """IQ (1.536 MS/s) -> stereo audio (48 kHz), pilot/stereo state, RDS."""

    def __init__(self, rds_emit, deemph_us=50.0, fec=True):
        self.lo = np.tile(np.array([1, 1j, -1, -1j], dtype=np.complex64), BLOCK // 4)
        self.dec1 = FirDecimator(signal.firwin(33, 200e3, fs=FS_IQ), DEC1)
        self.mpx_dec = FirDecimator(signal.firwin(65, 80e3, fs=FS_IQ // DEC1), DEC2)
        self.dec2 = None
        self.set_bandwidth(200e3)
        self.prev = 0j
        L = BLOCK // (DEC1 * DEC2)
        n = np.arange(192)
        rep = L // 192
        self.osc19 = np.tile(np.exp(-2j * np.pi * 19 * n / 192), rep)
        self.e2 = np.tile(np.exp(2j * np.pi * 38 * n / 192), rep)
        self.e3 = np.tile(np.exp(2j * np.pi * 57 * n / 192), rep)
        self.sos_p = signal.butter(4, 200, fs=FS, output="sos")
        self.zi_r = np.zeros((self.sos_p.shape[0], 2))
        self.zi_i = np.zeros((self.sos_p.shape[0], 2))
        lp = signal.firwin(193, 15e3, fs=FS)
        self.aud_m = FirDecimator(lp, AUD_DEC)
        self.aud_s = FirDecimator(lp, AUD_DEC)
        self.rds_lp = FirDecimator(signal.firwin(385, 2800, fs=FS), RDS_DEC)
        self.rds = RdsDecoder(rds_emit, fec)
        self.acc = 0j
        self.acc_n = 0
        self.alpha = 0.0
        self.pilot = 0.0
        self.gst = 0.0
        self.force_mono = False
        self.set_deemphasis(0 if deemph_us == 50 else 1)
        self.zde = [None, None]

    def reset_rds(self):
        """Forget everything RDS-related (call on retune): bit sync AND the
        57 kHz carrier-phase estimate, which is station specific."""
        self.rds.reset()
        self.acc = 0j
        self.acc_n = 0
        self.alpha = 0.0

    def set_bandwidth(self, bw_hz):
        # channel filter runs at 384 kHz (no decimation) so >190 kHz is possible
        bw_hz = float(min(max(bw_hz, 56e3), 230e3))
        self.dec2 = FirDecimator(signal.firwin(97, bw_hz / 2, fs=FS_IQ // DEC1), 1)

    def set_deemphasis(self, mode):
        if mode == 2:
            self.de_b = self.de_a = None
        else:
            tau = (50e-6, 75e-6)[mode]
            a = np.exp(-1.0 / (FS_AUD * tau))
            self.de_b, self.de_a = [1 - a], [1, -a]
        self.zde = [None, None]

    def _deemph(self, x, ch):
        if self.de_b is None:
            return x
        if self.zde[ch] is None:
            self.zde[ch] = signal.lfilter_zi(self.de_b, self.de_a) * x[0]
        y, self.zde[ch] = signal.lfilter(self.de_b, self.de_a, x, zi=self.zde[ch])
        return y

    def process(self, iq):
        """iq: complex64 array of BLOCK samples. Returns (audio[N,2] float32,
        power (linear, full-scale=1), stereo_flag)."""
        x = self.dec2.process(self.dec1.process(iq * self.lo))
        return self.process_baseband(x)

    def process_baseband(self, x):
        power = float(np.mean(x.real.astype(np.float64) ** 2 + x.imag.astype(np.float64) ** 2))
        # --- FM discriminator at 384 kHz, scaled so +/-75 kHz deviation = +/-1.0,
        #     then MPX decimated to 192 kHz
        xe = np.concatenate(([self.prev], x))
        self.prev = x[-1]
        fs2 = FS_IQ // DEC1
        mpx = np.angle(xe[1:] * np.conj(xe[:-1])).astype(np.float64) * (fs2 / (2 * np.pi * 75e3))
        mpx = self.mpx_dec.process(mpx)

        # --- 19 kHz pilot phasor (no PLL: mix to DC and low-pass)
        w = mpx * self.osc19
        zr, self.zi_r = signal.sosfilt(self.sos_p, w.real, zi=self.zi_r)
        zi_, self.zi_i = signal.sosfilt(self.sos_p, w.imag, zi=self.zi_i)
        z = zr + 1j * zi_
        zm = np.abs(z)
        zn = z / np.maximum(zm, 1e-9)

        # --- stereo: L+R baseband and L-R from 38 kHz (= 2x pilot phase)
        sub38 = np.imag(-self.e2 * zn ** 2)
        m = self.aud_m.process(mpx)
        s = self.aud_s.process(2.0 * mpx * sub38)
        self.pilot = 0.7 * self.pilot + 0.3 * float(zm.mean())
        detect = float(np.clip((self.pilot - 0.015) / 0.015, 0, 1))
        target = 0.0 if self.force_mono else detect
        g = np.linspace(self.gst, target, len(m), endpoint=False)
        self.gst = target
        s = s * g
        left = self._deemph(m + s, 0)
        right = self._deemph(m - s, 1)
        audio = np.column_stack((left, right)).astype(np.float32)

        # --- RDS: 57 kHz = 3x pilot phase (quadrature ambiguity resolved below)
        c3 = self.e3 * (-1j) * zn ** 3
        b = (mpx * np.conj(c3)).astype(np.complex64)
        bd = self.rds_lp.process(b)
        # running average at first (locks in one block), then 0.98 leaky
        k = min(0.98, self.acc_n / (self.acc_n + 1.0))
        self.acc_n += 1
        self.acc = k * self.acc + complex(np.sum(bd * bd))
        ang = 0.5 * np.angle(self.acc)
        ang += np.round((self.alpha - ang) / np.pi) * np.pi
        self.alpha = ang
        self.rds.feed((bd * np.exp(-1j * ang)).real.astype(np.float64))
        return audio, power, detect > 0.5  # pilot present (independent of forced mono)


# ----------------------------------------------------------------------------
# Audio output
# ----------------------------------------------------------------------------
class AudioOut:
    def __init__(self, device):
        import sounddevice as sd
        self.q = queue.Queue(maxsize=24)
        self.stream = sd.OutputStream(samplerate=FS_AUD, channels=2, dtype="float32",
                                      device=device, latency="high")
        self.stream.start()
        threading.Thread(target=self._run, daemon=True).start()

    def put(self, block):
        try:
            self.q.put_nowait(block)
        except queue.Full:
            try:
                self.q.get_nowait()
            except queue.Empty:
                pass

    def _run(self):
        while self.q.qsize() < 3:  # small prebuffer to ride out jitter
            time.sleep(0.02)
        while True:
            try:
                self.stream.write(self.q.get())
            except Exception as e:  # keep running on transient device errors
                log("audio error:", e)
                time.sleep(0.2)


# ----------------------------------------------------------------------------
# Receiver (SDR thread + state) and XDR server
# ----------------------------------------------------------------------------
class Receiver:
    def __init__(self, args, broadcast):
        self.args = args
        self.broadcast = broadcast
        self.lock = threading.Lock()
        self.pending = {}
        self.freq_khz = int(round(args.freq * 1000))
        # Analog tuner gain: "auto" or a dB value. Kept here (not only on the SDR) so a change
        # made while the dongle is closed/parked for HD is applied the next time it opens.
        self.gain = "auto" if args.gain == "auto" else float(args.gain)
        self.gains = list(DEFAULT_GAINS)
        # The RTL-SDR can't report what level its auto mode (AGC) picked, so remember the last
        # manual level instead: it is what "manual" returns to and what the UI shows in auto.
        self.last_manual = None if self.gain == "auto" else self.gain
        self.on_gain_change = None   # set by XdrServer: called whenever gain state changes
        self.volume = 100
        self.deemph = 0 if args.deemph == 50 else 1
        self.mono = 0
        self.active = False
        self.parked = False   # True while HD server holds the dongle (xdrd 'X')
        self.running = True
        self.mute = 0
        self.echo = {}  # last-seen values of passthrough commands
        self.last_level = 0.0
        self.last_stereo = False
        # Signal meter: smoothed level in dBFS (optionally gain-compensated, see --sig-gain-comp).
        # level (dBf-like, 0..120) = sig_db + sig_offset.  sig_offset is the calibration constant.
        self.sig_db = None
        self.last_dbfs = float("nan")
        self.sig_offset = args.sig_offset
        # Anchors of the dBf mapping, in "base" units (= sig_db + sig_offset): empty static and
        # a strong local map to TEF6686-style dBf values; everything between is interpolated.
        self.sig_anchors = [args.sig_static_in, args.sig_static_out,
                            args.sig_strong_in, args.sig_strong_out]
        self.build_sig_map()
        self.demod = Demod(self.broadcast, args.deemph, not args.no_rds_fec)
        self.bw_hz = int(args.bandwidth * 1000)
        self.filter_idx = min(range(len(FILTERS_KHZ)), key=lambda i: abs(FILTERS_KHZ[i] - args.bandwidth))
        self.demod.set_bandwidth(self.bw_hz)
        self.audio = None if args.no_audio else AudioOut(args.audio_device)
        self.sdr = None
        self.reader = None
        self.iq_q = queue.Queue(maxsize=40)
        self.overruns = 0
        threading.Thread(target=self._loop, daemon=True).start()

    # ---- control (called from client threads) ----
    def start(self):
        """Normal start (xdrd 'x') — take the dongle and demodulate."""
        self.parked = False
        self.active = True
        self.mute = 2

    def stop(self):
        """Full stop (no clients left)."""
        self.parked = False
        self.active = False

    def park(self):
        """Release the dongle for HD (xdrd 'X') but keep the TCP session alive.
        Status heartbeats continue so FM-DX Webserver does not show offline."""
        self.parked = True
        self.active = False

    def request(self, key, val):
        with self.lock:
            self.pending[key] = val

    def set_gain(self, mode, db=None):
        """mode 'auto' or 'manual'. Manual snaps to the nearest step the tuner supports."""
        if mode == "auto":
            self.gain = "auto"
        else:
            if db is None:
                # auto -> manual without a value: go back to the last manual level
                db = self.last_manual if self.last_manual is not None else self._current_gain_db()
            self.gain = min(self.gains, key=lambda g: abs(g - db))
            self.last_manual = self.gain
        self.request("gain", self.gain)
        what = "auto" if self.gain == "auto" else "manual, %.1f dB" % self.gain
        log("gain changed:", what + ("" if self.sdr is not None else " (will apply when the dongle opens)"))
        if self.on_gain_change:
            self.on_gain_change()

    def _current_gain_db(self):
        sdr = self.sdr
        if sdr is not None:
            try:
                return float(sdr.gain)
            except Exception:
                pass
        return self.gains[len(self.gains) // 2]

    # ---- SDR thread ----
    def _open(self):
        from rtlsdr import RtlSdr
        sdr = RtlSdr(device_index=self.args.device_index)
        sdr.sample_rate = FS_IQ
        sdr.center_freq = self.freq_khz * 1000 + LO_OFFSET
        if self.args.ppm:
            sdr.freq_correction = self.args.ppm
        try:
            valid = [float(g) for g in sdr.valid_gains_db]
            if valid:
                self.gains = valid
                if self.gain != "auto":
                    self.gain = min(valid, key=lambda g: abs(g - self.gain))
                if self.last_manual is not None:
                    self.last_manual = min(valid, key=lambda g: abs(g - self.last_manual))
        except Exception:
            pass
        self._apply_gain(sdr)
        log("RTL-SDR opened, gain:", self.gain)
        if self.on_gain_change:
            self.on_gain_change()
        return sdr

    def _apply_gain(self, sdr):
        try:
            sdr.gain = "auto" if self.gain == "auto" else float(self.gain)
        except Exception as e:
            log("could not set gain:", e)

    def _apply_pending(self):
        with self.lock:
            p, self.pending = self.pending, {}
        if "freq" in p:
            self.sdr.center_freq = p["freq"] * 1000 + LO_OFFSET
            self.sig_db = None   # new station: let the meter jump instead of sliding
            self.demod.reset_rds()
            self.mute = 2
        if "bw" in p:
            self.demod.set_bandwidth(p["bw"])
        if "deemph" in p:
            self.demod.set_deemphasis(p["deemph"])
        if "mono" in p:
            self.demod.force_mono = bool(p["mono"])
        if "gain" in p:
            self._apply_gain(self.sdr)

    def _start_reader(self):
        """USB reads run in their own thread using librtlsdr's asynchronous
        API, which buffers continuously. (Synchronous reads drop samples
        while the DSP is busy, which sounds like stuttering static.)"""
        sdr = self.sdr

        def cb(samples, ctx):
            try:
                self.iq_q.put_nowait(np.asarray(samples, dtype=np.complex64))
            except queue.Full:
                self.overruns += 1

        def run():
            try:
                sdr.read_samples_async(cb, BLOCK)
            except Exception as e:
                if self.sdr is sdr:
                    log("SDR read error:", e)

        self.reader = threading.Thread(target=run, daemon=True)
        self.reader.start()

    def _close(self):
        sdr, self.sdr = self.sdr, None
        if sdr is None:
            return
        try:
            sdr.cancel_read_async()
        except Exception:
            pass
        if self.reader:
            self.reader.join(timeout=2)
            self.reader = None
        try:
            sdr.close()
        except Exception:
            pass
        while not self.iq_q.empty():
            try:
                self.iq_q.get_nowait()
            except queue.Empty:
                break

    def current_gain_db(self):
        """Tuner gain used to refer the reading back to the antenna input.  In auto mode the
        RTL-SDR can't report its AGC gain, so a nominal value (--sig-auto-gain) is assumed."""
        if self.gain == "auto":
            return self.args.sig_auto_gain
        return min(self.gains, key=lambda g: abs(g - self.gain)) if self.gains else self.gain

    def signal_level(self, power):
        """Convert in-channel IQ power to the 0..120 'dBf-like' value sent in S lines."""
        a = self.args
        dbfs = 10 * np.log10(power + 1e-12)
        if a.sig_floor is not None or a.sig_ceil is not None:
            # legacy linear mapping, kept for anyone who set --sig-floor / --sig-ceil
            lo = -65.0 if a.sig_floor is None else a.sig_floor
            hi = -5.0 if a.sig_ceil is None else a.sig_ceil
            return float(np.clip((dbfs - lo) / (hi - lo) * 120, 0, 120))
        self.last_dbfs = dbfs
        # Raw level by default: more RF / more tuner gain -> higher reading.  --sig-gain-comp
        # subtracts that fraction of the tuner gain (1.0 = refer back to the antenna input).
        ref = dbfs - a.sig_gain_comp * self.current_gain_db()
        prev = self.sig_db
        if prev is None or abs(ref - prev) > 10:      # first reading / retune: jump
            self.sig_db = ref
        else:                                         # fast attack, slower release
            k = 0.5 if ref > prev else 0.2
            self.sig_db = prev + k * (ref - prev)
        return float(np.clip(self.map_level(self.sig_db + self.sig_offset), 0, 120))

    # ---- dBf mapping: smooth, monotonic, 1 dB/dB outside the anchored range ----
    def build_sig_map(self):
        s_in, s_out, t_in, t_out = self.sig_anchors
        pad = 15.0
        self._mx = np.array([s_in - pad, s_in, t_in, t_in + pad])
        self._my = np.array([s_out - pad, s_out, t_out, t_out + pad])
        self._pchip = PchipInterpolator(self._mx, self._my)
        gx = np.linspace(self._mx[0], self._mx[-1], 4001)
        self._gx, self._gy = gx, self._pchip(gx)

    def map_level(self, base):
        if base <= self._mx[0]:
            return float(self._my[0] + base - self._mx[0])
        if base >= self._mx[-1]:
            return float(self._my[-1] + base - self._mx[-1])
        return float(self._pchip(base))

    def unmap_level(self, dbf):
        if dbf <= self._my[0]:
            return float(self._mx[0] + dbf - self._my[0])
        if dbf >= self._my[-1]:
            return float(self._mx[-1] + dbf - self._my[-1])
        return float(np.interp(dbf, self._gy, self._gx))

    def calibrate_signal(self, true_dbf):
        """Make the meter read true_dbf right now (feed a known level / signal generator)."""
        if self.sig_db is None:
            return False
        self.sig_offset = self.unmap_level(float(true_dbf)) - self.sig_db
        return True

    def anchor_signal(self, which):
        """Record the current reading as the 'static' (empty channel) or 'strong' anchor."""
        if self.sig_db is None:
            return "no signal reading yet - tune a station first"
        base = self.sig_db + self.sig_offset
        a = list(self.sig_anchors)
        if which == "static":
            a[0] = base
        else:
            a[2] = base
        if a[2] - a[0] < 5:
            return "static and strong anchors must be at least 5 dB apart (static=%.1f, strong=%.1f)" % (a[0], a[2])
        self.sig_anchors = a
        self.build_sig_map()
        return "%s anchor set at base %.1f -> now maps to %.1f dBf" % (
            which, base, a[1] if which == "static" else a[3])

    def _loop(self):
        a = self.args
        nblk = 0
        stereo = False
        last_over = 0
        last_park_beat = 0.0
        while self.running:
            if not self.active:
                self._close()
                # While parked for HD, keep sending status so the webserver
                # does not treat the tuner as disconnected.
                if self.parked:
                    now = time.time()
                    if now - last_park_beat >= 0.2:
                        last_park_beat = now
                        ch = "s" if self.last_stereo else "m"
                        if self.demod.force_mono:
                            ch = ch.upper()
                        # Hold last known level (or a mid value) so SIGNAL isn't empty
                        level = self.last_level if self.last_level > 0 else 40.0
                        self.broadcast("S%s%.1f,0,0" % (ch, level))
                    time.sleep(0.05)
                else:
                    time.sleep(0.05)
                continue
            try:
                if self.sdr is None:
                    self.sdr = self._open()
                    self._start_reader()
                self._apply_pending()
                try:
                    iq = self.iq_q.get(timeout=2.0)
                except queue.Empty:
                    log("no samples from RTL-SDR, reopening")
                    self._close()
                    continue
                t0 = time.time()
                audio, power, stereo = self.demod.process(iq)
                if time.time() - t0 > 0.045:
                    log("warning: DSP is too slow for real time")
            except Exception as e:
                log("SDR error:", e)
                self._close()
                time.sleep(1.0)
                continue
            if self.overruns != last_over:
                log("warning: dropped %d IQ blocks (CPU too slow?)" % (self.overruns - last_over))
                last_over = self.overruns
            if self.mute > 0:
                self.mute -= 1
                audio[:] = 0
            elif self.volume != 100:
                audio *= self.volume / 100.0
            if self.audio:
                self.audio.put(np.clip(audio, -1, 1))
            nblk += 1
            if a.debug and nblk % 20 == 0:
                log("pilot=%.4f (stereo needs >0.015, full at 0.030) detected=%s forced_mono=%s" % (
                    self.demod.pilot, stereo, self.demod.force_mono))
            if nblk % 2 == 0:  # ~10 Hz status
                level = self.signal_level(power)
                self.last_level = level
                self.last_stereo = stereo
                ch = "s" if stereo else "m"
                if self.demod.force_mono:
                    ch = ch.upper()  # XDR convention: uppercase = mono forced
                self.broadcast("S%s%.1f,0,0" % (ch, level))
        self._close()


class XdrServer:
    def __init__(self, args):
        self.args = args
        self.clients = {}
        self.connections = set()
        self.gain_subs = set()   # clients that opted in to gain status lines ("g" command)
        self.clock = threading.Lock()
        self.rx = Receiver(args, self.broadcast)
        self.rx.on_gain_change = self.send_gain_status

    def gain_line(self):
        rx = self.rx
        mode = "auto" if rx.gain == "auto" else "manual"
        db = rx.gain if rx.gain != "auto" else -1          # auto: the real level is unknowable
        last = rx.last_manual if rx.last_manual is not None else -1
        return "g%s,%.1f,%.1f,%s" % (mode, db, last, ",".join("%.1f" % g for g in rx.gains))

    def send_gain_status(self, only=None):
        """Gain status goes only to clients that asked for it, so the webserver's own
        connection never sees a line type it does not know."""
        data = (self.gain_line() + "\n").encode()
        with self.clock:
            targets = [only] if only is not None else list(self.gain_subs)
            for c in targets:
                lk = self.clients.get(c)
                if lk is None:
                    continue
                try:
                    with lk:
                        c.sendall(data)
                except OSError:
                    self.clients.pop(c, None)
                    self.gain_subs.discard(c)

    def broadcast(self, line):
        data = (line + "\n").encode()
        with self.clock:
            for c, lk in list(self.clients.items()):
                try:
                    with lk:
                        c.sendall(data)
                except OSError:
                    self.clients.pop(c, None)

    def serve(self):
        srv = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
        srv.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
        srv.bind((self.args.host, self.args.port))
        srv.listen(5)
        log("xdrd server listening on %s:%d" % (self.args.host, self.args.port))
        while True:
            c, addr = srv.accept()
            with self.clock:
                if len(self.connections) >= MAX_CLIENTS:
                    c.close()
                    continue
                self.connections.add(c)
            threading.Thread(target=self._client, args=(c, addr), daemon=True).start()

    def _client(self, c, addr):
        log("client connected:", addr[0])
        c.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
        f = c.makefile("rb")
        try:
            salt = "".join(secrets.choice(string.ascii_letters) for _ in range(16))
            c.sendall((salt + "\n").encode())
            c.settimeout(10)
            auth_line = f.readline(128)
            if len(auth_line) >= 128 or not auth_line.endswith(b"\n"):
                return
            got = auth_line.decode(errors="ignore").strip().lower()
            want = hashlib.sha1((salt + self.args.password).encode()).hexdigest()
            if got != want:
                c.sendall(b"a0\n")
                log("authentication failed:", addr[0])
                return
            c.settimeout(None)
            with self.clock:
                self.clients[c] = threading.Lock()
            while True:
                raw = f.readline(MAX_COMMAND_LINE + 1)
                if not raw:
                    break
                if len(raw) > MAX_COMMAND_LINE or not raw.endswith(b"\n"):
                    break
                self.command(raw.decode(errors="ignore").strip(), c)
        except (OSError, ValueError):
            pass
        finally:
            with self.clock:
                self.clients.pop(c, None)
                self.connections.discard(c)
                self.gain_subs.discard(c)
                # gain-control clients don't count as listeners: they must not keep the SDR running
                empty = not any(x not in self.gain_subs for x in self.clients)
            try:
                c.close()
            except OSError:
                pass
            log("client disconnected:", addr[0])
            if empty:
                self.rx.stop()

    # ---- live control from the terminal running this program ----
    def console_command(self, line):
        parts = line.strip().lower().split()
        if not parts:
            return ""
        rx = self.rx
        if parts[0] in ("bw", "bandwidth"):
            if len(parts) == 1:
                return "bandwidth: %d kHz" % (rx.bw_hz // 1000)
            try:
                khz = float(parts[1])
            except ValueError:
                return "usage: bw <kHz>   e.g. bw 150"
            if not 100 <= khz <= 230:
                return "bandwidth must be between 100 and 230 kHz"
            rx.bw_hz = int(khz * 1000)
            rx.request("bw", rx.bw_hz)
            self.broadcast("W%d" % rx.bw_hz)  # keep connected clients in sync
            return "bandwidth set to %d kHz" % khz
        if parts[0] in ("sig", "signal"):
            usage = "usage: sig | sig cal <dBf> | sig anchor static|strong | sig offset <value>"
            if len(parts) == 1:
                return "signal: %.1f dBf (raw %.1f dBFS, base %.1f, offset %+.1f, gain %.1f dB, anchors %s)" % (
                    rx.last_level, rx.last_dbfs,
                    (rx.sig_db + rx.sig_offset) if rx.sig_db is not None else float("nan"),
                    rx.sig_offset, rx.current_gain_db(),
                    " ".join("%.1f" % v for v in rx.sig_anchors))
            try:
                if parts[1] == "cal" and len(parts) == 3:
                    if not rx.calibrate_signal(float(parts[2])):
                        return "no signal reading yet - tune a station first"
                    return "calibrated: offset now %+.2f (use --sig-offset %.2f to keep it)" % (
                        rx.sig_offset, rx.sig_offset)
                if parts[1] == "anchor" and len(parts) == 3 and parts[2] in ("static", "strong"):
                    return rx.anchor_signal(parts[2])
                if parts[1] == "offset" and len(parts) == 3:
                    rx.sig_offset = float(parts[2])
                    return "signal offset set to %+.2f" % rx.sig_offset
            except ValueError:
                pass
            return usage
        return "commands: bw <kHz> (100-230), bw (show current), sig (signal meter; sig cal <dBf>)"

    def console(self):
        if not sys.stdin or not sys.stdin.isatty():
            return
        log("terminal control: type 'bw 150' to change bandwidth (kHz), 'bw' to show it")
        for line in sys.stdin:
            msg = self.console_command(line)
            if msg:
                log(msg)

    # ---- xdrd command set ----
    def command(self, line, client=None):
        if not line:
            return
        rx, cmd, arg = self.rx, line[0], line[1:]
        if self.args.debug:
            log("cmd:", line)
        try:
            if cmd == "x":
                # While HD holds the dongle, ignore start requests from the
                # webserver (they cause park/unpark fighting). HD clears park
                # with "X0" before we accept "x" again.
                if rx.parked:
                    if self.args.debug:
                        log("ignoring x while parked for HD")
                    return
                rx.start()
                self.broadcast("OK")
                self.broadcast("T%d" % rx.freq_khz)
                self.broadcast("M0")
                self.broadcast("Y%d" % rx.volume)
                self.broadcast("D%d" % rx.deemph)
                self.broadcast("B%d" % rx.mono)
                self.broadcast("W%d" % rx.bw_hz)
                self.broadcast("F%d" % rx.filter_idx)
            elif cmd == "X":
                # X / X1 = park for HD (release dongle, keep TCP session)
                # X0    = clear park so a following "x" can start analog again
                if arg.strip() in ("0", "off", "OFF"):
                    if rx.parked:
                        rx.parked = False
                        log("unpark: HD released dongle, ready for analog")
                    return
                rx.park()
                log("parked: dongle released for HD (webserver session stays up)")
            elif cmd == "T":
                khz = int(float(arg))
                if 64000 <= khz <= 110000:
                    rx.freq_khz = khz
                    rx.request("freq", khz)
                self.broadcast("T%d" % rx.freq_khz)
            elif cmd == "Y":
                rx.volume = max(0, min(100, int(float(arg))))
                self.broadcast("Y%d" % rx.volume)
            elif cmd == "D":
                rx.deemph = max(0, min(2, int(arg)))
                rx.request("deemph", rx.deemph)
                self.broadcast("D%d" % rx.deemph)
            elif cmd == "B":
                rx.mono = 1 if int(arg) else 0
                rx.request("mono", rx.mono)
                self.broadcast("B%d" % rx.mono)
            elif cmd == "W":
                v = int(float(arg))
                if v > 0:
                    rx.bw_hz = v if v >= 1000 else v * 1000
                    rx.request("bw", rx.bw_hz)
                self.broadcast("W%d" % rx.bw_hz)
            elif cmd == "F":
                idx = int(arg)
                if idx < 0:  # "auto" -> default 200 kHz
                    khz = FILTERS_KHZ[DEFAULT_FILTER]
                else:
                    khz = FILTERS_KHZ[min(idx, len(FILTERS_KHZ) - 1)]
                rx.filter_idx = idx
                rx.bw_hz = khz * 1000
                rx.request("bw", rx.bw_hz)
                self.broadcast("F%d" % idx)
            elif cmd == "g":
                # Analog tuner gain (lower case: upper-case G is XDR's own gain command).
                #   g            -> subscribe + report current gain
                #   gauto        -> automatic gain
                #   gmanual      -> manual, keep current level
                #   g<dB>        -> manual at that level (snaps to a supported step)
                # Reply: g<auto|manual>,<current dB or -1 in auto>,<last manual dB or -1>,<steps...>
                a = arg.strip().lower()
                if client is not None:
                    with self.clock:
                        self.gain_subs.add(client)
                if a == "auto":
                    rx.set_gain("auto")          # notifies every subscriber, including this client
                elif a == "manual":
                    rx.set_gain("manual")
                elif a and 0 <= float(a) <= 60:
                    rx.set_gain("manual", float(a))
                else:
                    self.send_gain_status(only=client)   # plain query
            elif cmd == "M":
                self.broadcast("M0")  # FM only
            elif cmd in "AGZNIQC":
                self.broadcast(line)   # accepted/echoed, no effect on RTL-SDR
            # anything else (scan commands etc.) is ignored
        except ValueError:
            pass


def list_audio():
    import sounddevice as sd
    print(sd.query_devices())


def main():
    ap = argparse.ArgumentParser(description="RTL-SDR FM tuner with xdrd-compatible server")
    ap.add_argument("--host", default="127.0.0.1", help="bind address (0.0.0.0 for all interfaces)")
    ap.add_argument("--port", type=int, default=7373)
    ap.add_argument("--password", default="", help="xdrd password (empty = empty password)")
    ap.add_argument("--device-index", type=int, default=0)
    ap.add_argument("--gain", default="auto", help="'auto' or tuner gain in dB (e.g. 30)")
    ap.add_argument("--ppm", type=int, default=0, help="frequency correction in ppm")
    ap.add_argument("--freq", type=float, default=87.5, help="start frequency in MHz")
    ap.add_argument("--bandwidth", type=float, default=200.0,
                    help="channel bandwidth in kHz (100-230); can also be changed live")
    ap.add_argument("--deemph", type=int, choices=(50, 75), default=50, help="de-emphasis in us")
    ap.add_argument("--audio-device", default=None, help="sounddevice name or index")
    ap.add_argument("--no-audio", action="store_true")
    ap.add_argument("--no-rds-fec", action="store_true",
                    help="disable RDS burst-error correction (only pass CRC-clean blocks)")
    ap.add_argument("--debug", action="store_true", help="log commands and pilot level")
    ap.add_argument("--list-audio", action="store_true")
    ap.add_argument("--sig-offset", type=float, default=77.8,
                    help="signal meter calibration: base = dBFS - comp*gain + offset "
                         "(default is an estimate; calibrate with 'sig cal <dBf>' in the terminal)")
    ap.add_argument("--sig-gain-comp", type=float, default=0.0,
                    help="fraction of tuner gain subtracted from the meter (0 = raw level, so "
                         "more gain reads higher; 1 = refer to antenna input)")
    ap.add_argument("--sig-static-in", type=float, default=47.5,
                    help="meter base reading on an empty channel (static)")
    ap.add_argument("--sig-static-out", type=float, default=17.5,
                    help="dBf reported for empty static (~0-5 dB SNR in the webserver)")
    ap.add_argument("--sig-strong-in", type=float, default=72.5,
                    help="meter base reading on a strong 100 kW local")
    ap.add_argument("--sig-strong-out", type=float, default=80.0,
                    help="dBf reported for a strong local (~60-70 dB SNR in the webserver)")
    ap.add_argument("--sig-auto-gain", type=float, default=30.0,
                    help="gain (dB) assumed for the meter when the tuner is in auto gain")
    ap.add_argument("--sig-floor", type=float, default=None,
                    help="legacy: dBFS shown as 0 (overrides the calibrated meter if set)")
    ap.add_argument("--sig-ceil", type=float, default=None,
                    help="legacy: dBFS shown as 120 (overrides the calibrated meter if set)")
    args = ap.parse_args()
    if not args.password and args.host != "localhost":
        try:
            loopback = ipaddress.ip_address(args.host).is_loopback
        except ValueError:
            loopback = False
        if not loopback:
            ap.error("--password is required when --host is not a loopback address")
    if args.list_audio:
        list_audio()
        return
    if args.audio_device is not None and args.audio_device.isdigit():
        args.audio_device = int(args.audio_device)
    try:
        srv = XdrServer(args)
        threading.Thread(target=srv.console, daemon=True).start()
        srv.serve()
    except KeyboardInterrupt:
        pass


if __name__ == "__main__":
    main()
