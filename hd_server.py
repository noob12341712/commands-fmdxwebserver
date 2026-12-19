#!/usr/bin/env python3
"""
hd_server.py - HD Radio (NRSC-5) server that sits next to rtl_xdrd.py.

How it fits together
--------------------
  FM-DX Webserver ──xdrd protocol──▶ rtl_xdrd.py (owns the tuner when HD is off)
         │                               ▲
         │ plugin websocket              │ xdrd client link (park/resume + tuning)
         ▼                               │
  hdradio plugin (Node) ──JSON/TCP──▶ hd_server.py (owns the tuner in HD mode)
                                            ├─ analog FM stereo + RDS demod
                                            └─ shifted/resampled IQ ──▶ nrsc5

While HD mode is ON this program
  * asks rtl_xdrd to park, then opens the RTL-SDR at the analog chain's
    1 536 000 Hz rate and the same +384 kHz tuning offset,
  * runs analog FM stereo/RDS on the live IQ while shifting and resampling a
    second copy to the 1 488 375 Hz unsigned 8-bit stream `nrsc5` expects,
  * reads the decoded 44.1 kHz PCM back, resamples to 48 kHz and plays it on the
    SAME sound device rtl_xdrd uses (so the webserver's audio capture just works),
  * parses nrsc5's log output into station / title / artist / signal-quality state,
  * follows the frequency the webserver tunes (it hears rtl_xdrd's 'T' broadcasts),
  * pushes that state to the plugin as line-delimited JSON on a local TCP port.
  * automatically routes analog audio until HD audio locks, with analog fallback
    after HD synchronization is lost. User can force digital-only or analog-only.
When HD mode is turned OFF it releases the dongle and tells rtl_xdrd to resume.

The NRSC-5 decoding itself (OFDM, FEC, HDC audio codec) is done by the open-source
`nrsc5` program (https://github.com/theori-io/nrsc5) - it has to be installed and
on PATH (or pass --nrsc5 /path/to/nrsc5).  Everything around it is in this file.

Dependencies: numpy scipy pyrtlsdr sounddevice (same as rtl_xdrd.py) + nrsc5.
Put this file in the same folder as rtl_xdrd.py (it imports AudioOut/log from it).

Examples:
    python3 hd_server.py --audio-device "CABLE Input" --gain 40
    python3 hd_server.py --iq-file sample.cu8 --no-audio --no-xdr-link   # no hardware test
"""
import argparse
import atexit
import base64
import hashlib
import ipaddress
import json
import os
import queue
import re
import shlex
import shutil
import signal
import socket
import struct
import subprocess
import sys
import tempfile
import threading
import time
import zlib

import numpy as np
from scipy import signal

from rtl_xdrd import (AudioOut, Demod as AnalogDemod, BLOCK as FM_BLOCK, FS_AUD,
                       FS_IQ as FM_IQ_RATE, LO_OFFSET, list_audio, log)

FS_HD = 1_488_375          # IQ sample rate nrsc5 expects
IQ_BLOCK = 65_536          # samples per USB read (~44 ms, multiple of 256)
NRSC5_PCM_RATE = 44_100    # nrsc5 audio output rate
MAX_PROGRAM = 3            # HD1..HD4  ->  program 0..3
# Analog <-> HD hand-over on HD1, modelled on a car's HD Radio "blend":
#   * analog is the live reference and is never delayed;
#   * the HD audio is buffered and played back time-aligned to it (offset measured by envelope correlation);
#   * the HD audio is known ahead of time, so on a dropout the blend reaches analog just BEFORE the bad audio plays;
#   * after every dropout or audio mode change the old offset is thrown away and measured again.
HD_STABLE_SECS = 3.0       # HD audio must have been clean this long (behind the play point) before blending in
HD_DROP_SECS = 0.25        # HD audio missing this long = a dropout (fade to analog, then resync from scratch)
HD_SILENT_SECS = 0.5       # HD pure digital silence this long, while analog has sound, also counts as a dropout
HD_FADE_SECS = 0.025       # analog -> HD fade-in length (25 ms: effectively an instant, sample-aligned switch)
HD_FADEOUT_SECS = 0.025    # HD -> analog fade-out length (finishes right as the bad audio would start)
HD_FALLBACK_FADE = 0.5     # emergency: analog fades back in this fast if the HD buffer ran dry
HD_HOLD_SECS = 12.0        # only used if HD turns out to be BEHIND analog: how long delayed analog is kept
HD_CATCH_SECS = 0.5        # crossfade when delayed analog jumps forward to live
HD_CORR_MIN = 0.45         # minimum envelope correlation to accept an alignment measurement
HD_GAIN_MIN, HD_GAIN_MAX = 0.25, 4.0   # limits for matching HD loudness to analog (-12 .. +12 dB)
HD_MER_MIN = 1.8           # below this MER (dB, average of both sidebands) stay on analog
HD_ENV_DEC = 96            # audio samples per envelope point (~500 Hz)
HD_MEAS_TOL = 24           # two measurements this close (samples, 0.5 ms) count as consistent; they are sample-exact now
HD_REFINE_SPAN = 4 * HD_ENV_DEC   # waveform refinement searches +/- this many samples around the envelope match
HD_REFINE_BAND = (200.0, 6000.0)  # Hz: band both sources share, used for the sample-exact alignment
HD_REFINE_CORR_MIN = 0.3   # minimum waveform correlation for the refinement to be trusted
HD_REFINE_AMBIG = 0.9      # a second peak this fraction of the best one (and not adjacent) = ambiguous, keep the coarse match
MAX_NRSC5_LINE = 8192
LOGO_PROGRAMS = {0}        # station logos are saved to disk for these programs only (0 = HD1)
LOGO_PREFIX = "hd_logo_"   # every logo file we write starts with this, so cleanup never touches anything else
MAX_METADATA_TEXT = 512
HD_RESAMPLE_UP, HD_RESAMPLE_DOWN = 3969, 4096  # 1.536 MHz -> nrsc5's 1.488375 MHz


class AnalogRds:
    """Extract the common FM Program Service and RadioText fields from RDS groups."""
    def __init__(self, on_update):
        self.on_update = on_update
        self.ps = [' '] * 8
        self.rt = [' '] * 64
        self.rt_ab = None
        self._pi_seen = ""
        self._pi_n = 0
        self._diag = set()

    def reset(self):
        self.ps = [' '] * 8
        self.rt = [' '] * 64
        self.rt_ab = None
        self._pi_seen = ""
        self._pi_n = 0
        self.on_update(analog_ps="", analog_rt="", analog_pi="")

    def _pi(self, text):
        """PI arrives as its own 'P<4 hex>' line (XDR protocol), not inside the R group lines.
        Accept it once the same value has been seen twice in a row, to ignore bit-error noise."""
        pi = text.strip().upper()
        if len(pi) != 4 or any(ch not in "0123456789ABCDEF" for ch in pi) or pi == "0000":
            return
        if pi == self._pi_seen:
            self._pi_n += 1
        else:
            self._pi_seen, self._pi_n = pi, 1
        if self._pi_n >= 2:
            self.on_update(analog_pi=pi)

    @staticmethod
    def _chars(word):
        return ''.join(chr((word >> shift) & 0xff) for shift in (8, 0))

    def __call__(self, line):
        if line.startswith('P'):
            self._pi(line[1:5])
            return
        if not line.startswith('R'):
            # one-time diagnostic: which other line types does the demod hand us?
            if line[:1] not in self._diag and len(self._diag) < 8:
                self._diag.add(line[:1])
                log("HD: analog RDS: ignoring line type %r (%r)" % (line[:1], line[:20]))
            return
        if len(line) < 15:
            return
        try:
            b, c, d = (int(line[i:i + 4], 16) for i in (1, 5, 9))
        except ValueError:
            return
        group, version = (b >> 12) & 15, (b >> 11) & 1
        if group == 0:
            at = (b & 3) * 2
            self.ps[at:at + 2] = self._chars(d)
            ps = ''.join(self.ps).strip()
            if ps:
                self.on_update(analog_ps=ps)
        elif group == 2:
            ab = (b >> 4) & 1
            if self.rt_ab != ab:
                self.rt = [' '] * 64
                self.rt_ab = ab
            if version == 0:
                at = (b & 15) * 4
                chars = self._chars(c) + self._chars(d)
            else:
                at = (b & 15) * 2
                chars = self._chars(d)
            self.rt[at:at + len(chars)] = chars
            value = ''.join(self.rt).split('\r', 1)[0].strip()
            if value:
                self.on_update(analog_rt=value)

# Tuner gain.  The real list comes from the dongle once it is opened; this R820T
# table is only used until then (and for the slider before HD is first enabled).
DEFAULT_GAINS = [0.0, 0.9, 1.4, 2.7, 3.7, 7.7, 8.7, 12.5, 14.4, 15.7, 16.6, 19.7, 20.7,
                 22.9, 25.4, 28.0, 29.7, 32.8, 33.8, 36.4, 37.2, 38.6, 40.2, 42.1, 43.4,
                 43.9, 44.5, 48.0, 49.6]
AUTO_START_DB = 28.0       # where software auto-gain begins before it has measured anything
AUTO_PERIOD = 1.0          # seconds between auto-gain decisions (also the settle time)
AUTO_CLIP_FRAC = 0.0005    # >0.05 % of samples at the ADC rails -> overload, back off
AUTO_PEAK_HI = 0.98        # ADC peak (0..1) considered overloaded
AUTO_PEAK_LO = 0.45        # peak below this -> ADC badly under-used, raise gain
AUTO_UP_HOLD = 8.0         # after backing off, don't raise again for this long (no hunting)


# ----------------------------------------------------------------------------
# nrsc5 log parsing (pure function, unit-testable)
# ----------------------------------------------------------------------------
_TS = re.compile(r"^\s*\d{1,2}:\d{2}:\d{2}\s+")
_RE_COUNTRY = re.compile(r"^Country:\s*(\w+),\s*FCC facility ID:\s*(\d+)")
_RE_PROGRAM = re.compile(r"^Audio program\s+(\d+):\s*([^,]*),\s*type:\s*([^,]+?)(?:,|$)")
_RE_BITRATE = re.compile(r"^Audio bit rate:\s*([\d.]+)\s*kbps")
_RE_QUALITY = re.compile(r"^BER:\s*([0-9.eE+-]+),\s*MER:\s*(-?[\d.]+)\s*dB[^,]*,\s*(-?[\d.]+)\s*dB")
# newer nrsc5 builds log MER and BER as two separate lines
_RE_MER = re.compile(r"^MER:\s*(-?[\d.]+)\s*dB[^,]*,\s*(-?[\d.]+)\s*dB")
_RE_BER = re.compile(r"^BER:\s*([0-9.eE+-]+)")
# album art: nrsc5 logs every received file ("LOT file") and which file belongs to the
# current track ("XHDR ... lot=N")
_RE_LOT = re.compile(r"^LOT file:\s*(.*)$")
_RE_XHDR = re.compile(r"^XHDR:\s*(.*)$")
_RE_XHDR_POSITIONAL = re.compile(r"^(\d+)\s+([0-9A-Fa-f]{8})\s+(-?\d+)$")  # lot -1 = track has no image
_RE_HERE_IMAGE = re.compile(r"^HERE Image:\s*type=([A-Za-z_]+)\b.*?\bname=([^,]+?)\s*(?:,\s*size=\d+\s*)?$")
_F_LOT = re.compile(r"\blot=(-?\d+)")
_F_PORT = re.compile(r"\bport=([0-9A-Fa-f]+)")
# service table: "SIG Service: type=audio number=2 ..." followed by "  Data component: ... port=5202 ..."
_RE_SIG_SERVICE = re.compile(r"^SIG Service:\s*type=(\w+)\s+number=(\d+)")
_RE_SIG_DATA = re.compile(r"^\s*Data component:.*?\bport=([0-9A-Fa-f]+)")
_F_SIZE = re.compile(r"\bsize=(\d+)")
_F_MIME = re.compile(r"\bmime=([0-9A-Fa-f]+)")
_F_NAME = re.compile(r"\bname=(.*?)(?=\s+(?:size|mime|port|lot)=|$)")
_TEXT_FIELDS = {
    "Station name": "station", "Slogan": "slogan", "Message": "message",
    "Title": "title", "Artist": "artist", "Album": "album", "Genre": "genre",
}


def parse_nrsc5_line(line):
    """Turn one nrsc5 log line into a dict of state updates ({} if not recognised).
    A 'program_info' key carries (number, type_name) for the program list."""
    s = _TS.sub("", line.strip())
    if not s:
        return {}
    if s == "Synchronized":
        return {"synced": True}
    if s.startswith("Lost synchronization"):
        return {"synced": False, "ber": None, "mer_lo": None, "mer_hi": None}
    if s.startswith("Lost device"):
        return {"lost_device": True}
    m = _RE_COUNTRY.match(s)
    if m:
        return {"country": m.group(1), "fcc_id": int(m.group(2))}
    m = _RE_PROGRAM.match(s)
    if m:
        return {"program_info": (int(m.group(1)), m.group(3).strip())}
    m = _RE_BITRATE.match(s)
    if m:
        return {"bitrate": float(m.group(1))}
    m = _RE_QUALITY.match(s)
    if m:
        try:
            return {"ber": float(m.group(1)), "mer_lo": float(m.group(2)), "mer_hi": float(m.group(3))}
        except ValueError:
            return {}
    m = _RE_LOT.match(s)
    if m:
        rest = m.group(1)
        lot, name = _F_LOT.search(rest), _F_NAME.search(rest)
        if lot and name:
            size, mime, port = _F_SIZE.search(rest), _F_MIME.search(rest), _F_PORT.search(rest)
            return {"lot_file": (int(lot.group(1)), name.group(1).strip(),
                                 mime.group(1).upper() if mime else "", int(size.group(1)) if size else 0,
                                 int(port.group(1), 16) if port else None)}
        return {}
    m = _RE_XHDR.match(s)
    if m:
        rest = m.group(1).strip()
        # nrsc5 emits XHDR as: parameter MIME-type LOT. The MIME here is
        # the AAS object purpose, not the JPEG/PNG encoding of the LOT file.
        positional = _RE_XHDR_POSITIONAL.match(rest)
        if positional:
            return {"xhdr": (int(positional.group(1)), positional.group(2).upper(),
                             int(positional.group(3)))}
        lot = _F_LOT.search(rest)
        mime = _F_MIME.search(rest)
        if lot:
            return {"xhdr": (0, mime.group(1).upper() if mime else "", int(lot.group(1)))}
        return {}
    m = _RE_HERE_IMAGE.match(s)
    if m:
        return {"here_image": (m.group(1).upper(), m.group(2).strip())}
    m = _RE_MER.match(s)
    if m:
        try:
            return {"mer_lo": float(m.group(1)), "mer_hi": float(m.group(2))}
        except ValueError:
            return {}
    m = _RE_BER.match(s)
    if m:
        try:
            return {"ber": float(m.group(1))}
        except ValueError:
            return {}
    key, sep, val = s.partition(":")
    if sep and key in _TEXT_FIELDS:
        return {_TEXT_FIELDS[key]: val.strip()[:MAX_METADATA_TEXT]}
    return {}


# ----------------------------------------------------------------------------
# Shared state pushed to the plugin
# ----------------------------------------------------------------------------
class State:
    TRACK = ("title", "artist", "album", "genre")

    def __init__(self, freq_khz, program, volume=100):
        self.lock = threading.Lock()
        self.changed = threading.Event()
        self.starting = False
        self.d = {
            "enabled": False, "status": "off", "error": "",
            "freq_khz": freq_khz, "program": program, "volume": volume,
            "gain_mode": "auto", "gain_db": None, "gains": [], "gain_supported": True,
            "art_ids": {},
            "synced": False, "audio": False, "playing": "",   # playing: what is audible: hd | analog | ""
            "acquiring": False,   # good HD signal found, not audible yet (the web page flashes the HD light)
            "audio_mode": "auto", "analog_ps": "", "analog_rt": "", "analog_pi": "", "analog_stereo": False,
            "station": "", "slogan": "", "message": "", "country": "", "fcc_id": None,
            "title": "", "artist": "", "album": "", "genre": "", "bitrate": None,
            "ber": None, "mer_lo": None, "mer_hi": None,
            "programs": {},      # "0": "Classic Rock", ...
        }

    def get(self, k):
        with self.lock:
            return self.d[k]

    def _recompute(self):
        d = self.d
        if d["error"]:
            st = "error"
        elif not d["enabled"]:
            st = "off"
        elif d["synced"]:
            st = "locked"
        elif self.starting:
            st = "starting"
        else:
            st = "searching"
        if d["status"] != st:
            d["status"] = st
            return True
        return False

    def update(self, **kw):
        with self.lock:
            changed = False
            for k, v in kw.items():
                if self.d.get(k) != v:
                    self.d[k] = v
                    changed = True
            changed |= self._recompute()
        if changed:
            self.changed.set()

    def set_starting(self, flag):
        with self.lock:
            self.starting = flag
            changed = self._recompute()
        if changed:
            self.changed.set()

    def add_program(self, n, name):
        with self.lock:
            if self.d["programs"].get(str(n)) != name:
                self.d["programs"][str(n)] = name
                self.changed.set()

    def reset(self, track=True, station=True, programs=True):
        """Forget decoded metadata (on retune / program change / HD off)."""
        kw = {}
        if track:
            kw.update({k: "" for k in self.TRACK})
        if station:
            kw.update({"station": "", "slogan": "", "message": "", "country": "",
                       "fcc_id": None, "bitrate": None, "synced": False,
                       "ber": None, "mer_lo": None, "mer_hi": None})
        if programs:
            with self.lock:
                if self.d["programs"]:
                    self.d["programs"] = {}
                    self.changed.set()
        self.update(**kw)

    def snapshot(self):
        with self.lock:
            return json.loads(json.dumps(self.d))


class _Hist:
    """Ring buffer of stereo audio addressed by absolute sample index."""

    def __init__(self, cap):
        self.cap = cap
        self.buf = np.zeros((cap, 2), dtype=np.float32)
        self.end = 0       # absolute index one past the newest sample
        self.base = 0      # oldest index that belongs to the current continuous stretch

    def push(self, x):
        x = np.asarray(x, dtype=np.float32)
        if x.ndim == 1:
            x = np.stack((x, x), axis=1)
        n = len(x)
        if n == 0:
            return
        if n > self.cap:
            self.end += n - self.cap
            x, n = x[-self.cap:], self.cap
        self.buf[np.arange(self.end, self.end + n) % self.cap] = x
        self.end += n

    def clear(self):
        self.base = self.end

    def valid_start(self):
        return max(self.base, self.end - self.cap, 0)

    def get(self, a, n):
        if n <= 0 or a < self.valid_start() or a + n > self.end:
            return None
        return self.buf[np.arange(a, a + n) % self.cap]


def _envelope(x, dec):
    m = np.abs(x.mean(axis=1))
    k = len(m) // dec
    return np.sqrt(m[:k * dec].reshape(k, dec).mean(axis=1))


def _ncc_search(win_env, hist_env):
    """Slide win_env over hist_env; return (best index, normalized correlation)."""
    L = len(win_env)
    if len(hist_env) < L or L < 8:
        return None
    w0 = win_env - win_env.mean()
    ss = float((w0 ** 2).sum())
    if ss < 1e-9:
        return None
    corr = signal.correlate(hist_env, w0, mode="valid", method="fft")
    c1 = np.concatenate(([0.0], np.cumsum(hist_env)))
    c2 = np.concatenate(([0.0], np.cumsum(hist_env ** 2)))
    s1, s2 = c1[L:] - c1[:-L], c2[L:] - c2[:-L]
    var = np.maximum(s2 / L - (s1 / L) ** 2, 1e-12)
    ncc = corr / (np.sqrt(L * var) * np.sqrt(ss))
    m = int(np.argmax(ncc))
    return m, float(ncc[m])


def measure_hd_delta(an, hd, win_secs, fs):
    """Find delta such that analog sample a and HD sample a + delta carry the same audio.
    Normally the HD audio runs AHEAD of the analog (the station delays its analog), so the last
    few seconds of analog are looked for inside the buffered HD audio.  The opposite case (HD
    behind analog) is searched too.  Returns (delta, correlation) or None."""
    dec = HD_ENV_DEC
    win = int(win_secs * fs)
    best = None
    # HD ahead / aligned: analog window inside HD history
    as_ = max(an.valid_start(), an.end - win)
    ka0, ka1 = -(-as_ // dec), an.end // dec
    kh0, kh1 = -(-hd.valid_start() // dec), hd.end // dec
    if ka1 - ka0 >= int(1.5 * fs / dec) and kh1 - kh0 >= ka1 - ka0:
        xa, xh = an.get(ka0 * dec, (ka1 - ka0) * dec), hd.get(kh0 * dec, (kh1 - kh0) * dec)
        if xa is not None and xh is not None:
            r = _ncc_search(_envelope(xa, dec), _envelope(xh, dec))
            if r:
                best = (dec * (kh0 + r[0] - ka0), r[1])
    # HD behind: HD window inside analog history
    hs = max(hd.valid_start(), hd.end - win)
    kh0, kh1 = -(-hs // dec), hd.end // dec
    ka0, ka1 = -(-an.valid_start() // dec), an.end // dec
    if kh1 - kh0 >= int(1.5 * fs / dec) and ka1 - ka0 >= kh1 - kh0:
        xh, xa = hd.get(kh0 * dec, (kh1 - kh0) * dec), an.get(ka0 * dec, (ka1 - ka0) * dec)
        if xh is not None and xa is not None:
            r = _ncc_search(_envelope(xh, dec), _envelope(xa, dec))
            if r and (best is None or r[1] > best[1]):
                best = (dec * (kh0 - ka0 - r[0]), r[1])
    if best is None or best[1] < HD_CORR_MIN:
        return None
    return _refine_delta(an, hd, int(best[0]), int(win_secs * fs)), best[1]


_REFINE_SOS = None


def _refine_sos():
    global _REFINE_SOS
    if _REFINE_SOS is None:
        _REFINE_SOS = signal.butter(4, HD_REFINE_BAND, btype="bandpass", fs=float(FS_AUD), output="sos")
    return _REFINE_SOS


def _refine_delta(an, hd, delta, win):
    """The envelope match is only good to ~2 ms, enough to sound thin while both are mixed.
    Line the waveforms themselves up to the exact sample.

    Both clips are band-passed to the range analog and HD share (zero-phase, so the filter adds no
    delay of its own), then compared at every lag within +/- HD_REFINE_SPAN with a per-lag
    NORMALISED correlation.  The plain correlation used before favoured lags where the HD clip happened
    to be loud, which pulled the answer off by a few samples.  If the best peak is weak, or a second
    peak elsewhere is nearly as good (a sustained tone, a loop), the coarse match is kept rather than guessed."""
    r = HD_REFINE_SPAN
    e = 512                                         # filter edge transient, trimmed from both ends
    a0 = max(an.valid_start(), hd.valid_start() - delta + r)
    a1 = min(an.end, hd.end - delta - r)
    a0 = max(a0, a1 - win)
    n = a1 - a0
    if n < 2 * e + 8 * r:
        return delta
    a = an.get(a0, n)
    h = hd.get(a0 + delta - r, n + 2 * r)
    if a is None or h is None:
        return delta
    sos = _refine_sos()
    a = signal.sosfiltfilt(sos, a.mean(axis=1))[e:n - e]
    h = signal.sosfiltfilt(sos, h.mean(axis=1))[e:n - e + 2 * r]   # h[m + i] pairs with a[i] at lag m - r
    na = len(a)
    ea = float((a ** 2).sum())
    if ea <= 1e-12:
        return delta
    c = signal.correlate(h, a, mode="valid", method="fft")         # 2r + 1 lags
    cs = np.concatenate(([0.0], np.cumsum(h ** 2)))
    eh = cs[na:na + 2 * r + 1] - cs[:2 * r + 1]                   # energy of h under the window at each lag
    ncc = c / np.sqrt(ea * np.maximum(eh, 1e-12))
    m = int(np.argmax(ncc))
    best = float(ncc[m])
    if best < HD_REFINE_CORR_MIN:
        return delta            # waveforms too different to improve on the envelope match
    far = np.abs(np.arange(len(ncc)) - m) > 8
    if far.any() and float(ncc[far].max()) > HD_REFINE_AMBIG * best:
        return delta            # two equally good alignments: do not pick one
    return delta + m - r


def level_ratio(an, hd, delta, win):
    """Gain that makes the HD audio as loud as the same stretch of analog, or None."""
    a1 = min(an.end, hd.end - delta)
    a0 = max(an.valid_start(), hd.valid_start() - delta, a1 - win)
    if a1 - a0 < win // 2:
        return None
    pa = float(np.mean(an.get(a0, a1 - a0) ** 2))
    ph = float(np.mean(hd.get(a0 + delta, a1 - a0) ** 2))
    if pa < 1e-5 or ph < 1e-5:
        return None             # too quiet to judge
    return float(np.clip(np.sqrt(pa / ph), HD_GAIN_MIN, HD_GAIN_MAX))


def stereo_width(x):
    """Left-right difference compared with left+right, in dB.  -60 means mono (both channels identical)."""
    mid = float(np.mean((x[:, 0] + x[:, 1]) ** 2))
    side = float(np.mean((x[:, 0] - x[:, 1]) ** 2))
    return max(-60.0, 10 * np.log10(side / mid + 1e-12)) if mid > 0 else -60.0


def side_match(a, h):
    """How well the left-right parts of two aligned clips agree: 1 = same, 0 = unrelated, -1 = reversed."""
    sa, sh = a[:, 0] - a[:, 1], h[:, 0] - h[:, 1]
    den = float(np.sqrt(np.sum(sa ** 2) * np.sum(sh ** 2)))
    return float(np.sum(sa * sh)) / den if den > 0 else 0.0


def blend(a, h, b):
    """Mix analog a into HD h, where b runs 0..1.  The mono (L+R) part crossfades over the whole blend.
    The stereo (L-R) parts of the two sources can cancel each other, so those hand over quickly
    around the middle instead of overlapping for the whole fade."""
    bs = np.clip((b - 0.5) * 20.0 + 0.5, 0.0, 1.0)
    mid = (a[:, 0] + a[:, 1]) * (1.0 - b) + (h[:, 0] + h[:, 1]) * b
    side = (a[:, 0] - a[:, 1]) * (1.0 - bs) + (h[:, 0] - h[:, 1]) * bs
    return np.clip(np.stack((mid + side, mid - side), axis=1) * 0.5, -1.0, 1.0)


def soft_limit(x, knee=0.9):
    """Keep boosted HD peaks from hard clipping."""
    over = np.abs(x) - knee
    room = 1.0 - knee
    return np.where(over > 0, np.sign(x) * (knee + room * np.tanh(over / room)), x)


class Resampler:
    """resample_poly(160, 147) applied block by block.  Blocks are cut on
    multiples of 147 input samples so the polyphase phase restarts cleanly, and
    `pad` samples of context on each side hide the filter's edge effects."""
    UP, DOWN = 160, 147

    def __init__(self, channels=2, pad=147 * 2):
        self.pad = pad
        self.buf = np.zeros((pad, channels), dtype=np.float32)  # left context = silence

    def process(self, x):
        self.buf = np.concatenate((self.buf, x.astype(np.float32, copy=False)))
        n_new = ((len(self.buf) - 2 * self.pad) // self.DOWN) * self.DOWN
        if n_new <= 0:
            return np.zeros((0, self.buf.shape[1]), dtype=np.float32)
        seg = self.buf[: self.pad + n_new + self.pad]
        y = signal.resample_poly(seg, self.UP, self.DOWN, axis=0)
        a = self.pad * self.UP // self.DOWN
        b = (self.pad + n_new) * self.UP // self.DOWN
        self.buf = self.buf[n_new:]
        return y[a:b].astype(np.float32)


# ----------------------------------------------------------------------------
# IQ sources (RTL-SDR via pyrtlsdr, or a CU8 file for testing)
# ----------------------------------------------------------------------------
class RtlSource:
    supports_gain = True

    def __init__(self, args, sink):
        self.args, self.sink = args, sink
        self.sdr = None
        self.reader = None
        self.gains = []
        self._slock = threading.Lock()
        self._peak = 0.0       # ADC level stats since the last take_stats()
        self._clip = 0
        self._n = 0

    def open(self, freq_khz, gain_db=None):
        from rtlsdr import RtlSdr
        last = None
        for _ in range(12):  # rtl_xdrd needs a moment to let go of the dongle
            try:
                sdr = RtlSdr(device_index=self.args.device_index)
                break
            except Exception as e:  # noqa: BLE001 - pyrtlsdr raises bare exceptions
                last = e
                time.sleep(0.5)
        else:
            raise RuntimeError("cannot open RTL-SDR (is rtl_xdrd still holding it?): %s" % last)
        # Match rtl_xdrd's 1.536 MS/s and +384 kHz LO offset. This single stream
        # keeps the analog demodulator's expected input while HD gets a shifted,
        # resampled copy below.
        sdr.sample_rate = FM_IQ_RATE
        sdr.center_freq = freq_khz * 1000 + LO_OFFSET
        if self.args.ppm:
            sdr.freq_correction = self.args.ppm
        try:
            self.gains = sorted(float(g) for g in sdr.valid_gains_db)
        except Exception:  # noqa: BLE001
            self.gains = []
        sdr.gain = float(gain_db) if gain_db is not None else "auto"
        self.take_stats()  # forget anything measured on a previous run
        self.sdr = sdr
        log("HD: RTL-SDR opened at %.3f MHz, gain %s" % (freq_khz / 1000, sdr.gain))

        def cb(samples, ctx):
            a = np.asarray(samples, dtype=np.complex64)
            m = np.maximum(np.abs(a.real), np.abs(a.imag))   # 1.0 == ADC rail
            with self._slock:
                self._peak = max(self._peak, float(m.max()))
                self._clip += int(np.count_nonzero(m >= 0.99))
                self._n += m.size
            self.sink(a)

        def run():
            try:
                sdr.read_samples_async(cb, IQ_BLOCK)
            except Exception as e:  # noqa: BLE001
                if self.sdr is sdr:
                    log("HD: SDR read error:", e)

        self.reader = threading.Thread(target=run, daemon=True)
        self.reader.start()

    def set_freq(self, freq_khz):
        if self.sdr:
            self.sdr.center_freq = freq_khz * 1000 + LO_OFFSET

    def set_gain(self, db):
        sdr = self.sdr
        if sdr is None:
            return
        try:
            sdr.gain = float(db)
        except Exception as e:  # noqa: BLE001
            log("HD: could not set gain %.1f dB: %s" % (db, e))

    def take_stats(self):
        """(peak, clipped_fraction) of the IQ seen since the last call, or None if no data."""
        with self._slock:
            peak, clip, n = self._peak, self._clip, self._n
            self._peak, self._clip, self._n = 0.0, 0, 0
        return (peak, clip / n) if n else None

    def close(self):
        sdr, self.sdr = self.sdr, None
        if sdr is None:
            return
        try:
            sdr.cancel_read_async()
        except Exception:  # noqa: BLE001
            pass
        if self.reader:
            self.reader.join(timeout=2)
            self.reader = None
        try:
            sdr.close()
        except Exception:  # noqa: BLE001
            pass


class FileSource:
    """Loops a CU8 IQ recording (1 488 375 Hz) at real-time speed. For testing."""

    supports_gain = False
    gains = []

    def __init__(self, args, sink):
        self.path, self.sink = args.iq_file, sink
        self.run_flag = False
        self.t = None

    def set_gain(self, db):
        pass

    def take_stats(self):
        return None

    def open(self, freq_khz, gain_db=None):
        open(self.path, "rb").close()  # fail early if missing
        self.run_flag = True
        self.t = threading.Thread(target=self._run, daemon=True)
        self.t.start()
        log("HD: replaying IQ file", self.path)

    def _run(self):
        nbytes = IQ_BLOCK * 2
        period = IQ_BLOCK / FS_HD
        nxt = time.time()
        lo_down = np.array([1, -1j, -1, 1j], dtype=np.complex64)
        phase = 0
        with open(self.path, "rb") as f:
            while self.run_flag:
                b = f.read(nbytes)
                if len(b) < nbytes:
                    f.seek(0)
                    continue
                u = np.frombuffer(b, dtype=np.uint8).astype(np.float32)
                iq = ((u[0::2] - 127.5) / 127.5 + 1j * (u[1::2] - 127.5) / 127.5).astype(np.complex64)
                # CU8 test captures are centered on the station at FS_HD. Convert
                # them into the shared FM-rate, +384 kHz-offset stream shape.
                fm = signal.resample_poly(iq, 4096, 3969)
                fm *= lo_down[(np.arange(len(fm)) + phase) & 3]
                phase = (phase + len(fm)) & 3
                self.sink(fm.astype(np.complex64, copy=False))
                nxt += period
                time.sleep(max(0.0, nxt - time.time()))

    def set_freq(self, freq_khz):
        pass

    def close(self):
        self.run_flag = False
        if self.t:
            self.t.join(timeout=2)
            self.t = None


# ----------------------------------------------------------------------------
# nrsc5 decoder process
# ----------------------------------------------------------------------------
class Decoder:
    """One nrsc5 process decoding ONE HD program.

    nrsc5 takes its program on the command line and cannot change it while running, so
    switching programs means switching processes.  Several Decoders run side by side on
    the same IQ; only the *active* one (see is_active) is played and reported, the others
    keep decoding silently so a switch is instant.  Each Decoder keeps the metadata it has
    seen (self.meta) so it can be shown the moment it becomes active."""
    FEED_QUEUE_MAX = 300           # ~13 s of IQ; a decoder this far behind has stalled, drop instead of growing

    def __init__(self, args, program, state, on_pcm, is_active, art=None, art_dir=None):
        self.args, self.program, self.state = args, program, state
        self.on_pcm, self.is_active = on_pcm, is_active
        self.art, self.art_dir = art, art_dir
        self.proc = None
        self.resampler = Resampler()
        self.fresh = False         # reset the audio resampler before the next audible block
        self.last_audio = 0.0
        self.art_diag = 0
        self.meta = {}             # latest value of every state field this process has reported
        self.used = time.time()
        self.q = queue.Queue()     # IQ chunks for the writer thread (its own thread: a slow decoder never stalls the others)

    def start(self):
        cmd = [self.args.nrsc5, "-r", "-", "-o", "-", "-t", "raw"]
        if self.art_dir:
            cmd += ["--dump-aas-files", self.art_dir]
        cmd += shlex.split(self.args.nrsc5_args or "")
        cmd += [str(self.program)]
        if self.args.debug:
            log("HD: starting", " ".join(cmd))
        self.proc = subprocess.Popen(cmd, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                     stderr=subprocess.PIPE, bufsize=0)
        threading.Thread(target=self._writer, args=(self.proc,), daemon=True).start()
        threading.Thread(target=self._audio_reader, args=(self.proc,), daemon=True).start()
        threading.Thread(target=self._log_reader, args=(self.proc,), daemon=True).start()

    def alive(self):
        return self.proc is not None and self.proc.poll() is None

    def feed(self, data):
        if self.proc is not None and self.q.qsize() < self.FEED_QUEUE_MAX:
            self.q.put(data)

    def _writer(self, proc):
        while True:
            chunk = self.q.get()
            if chunk is None:
                return
            try:
                proc.stdin.write(chunk)
            except (BrokenPipeError, OSError, ValueError):
                return             # decoder died; the supervisor loop restarts it

    def stop(self):
        p, self.proc = self.proc, None
        if p is None:
            return
        self.q.put(None)
        try:
            p.stdin.close()
        except Exception:  # noqa: BLE001
            pass
        try:
            p.terminate()
        except Exception:  # noqa: BLE001
            pass
        # Reap in the background so stop() never blocks the worker thread.
        threading.Thread(target=self._reap, args=(p,), daemon=True).start()

    @staticmethod
    def _reap(p):
        try:
            p.wait(timeout=2)
        except Exception:  # noqa: BLE001
            try:
                p.kill()
            except Exception:  # noqa: BLE001
                pass

    def _audio_reader(self, proc):
        pending = b""
        first = True
        while True:
            try:
                chunk = proc.stdout.read(8192)
            except (OSError, ValueError):
                break
            if not chunk:
                break
            if proc is not self.proc:
                continue
            if first:
                first = False
                if chunk[:4] == b"RIFF":  # older nrsc5 builds ignore '-t raw' and write a WAV header
                    chunk = chunk[44:]
            pending += chunk
            n = len(pending) // 4 * 4
            if not n:
                continue
            buf, pending = pending[:n], pending[n:]
            if not self.is_active(self):
                self.fresh = True      # not audible: skip the resampling work entirely
                continue
            if self.fresh:
                self.resampler = Resampler()
                self.fresh = False
            pcm = np.frombuffer(buf, dtype="<i2").reshape(-1, 2).astype(np.float32) / 32768.0
            pcm = pcm[:, ::-1]      # HD comes out left/right reversed compared with analog
            out = self.resampler.process(pcm)
            if len(out):
                self.last_audio = time.time()
                self.on_pcm(self, out)

    def _log_reader(self, proc):
        sig_prog = None
        while True:
            raw = proc.stderr.readline(MAX_NRSC5_LINE + 1)
            if not raw:
                break
            if len(raw) > MAX_NRSC5_LINE:
                # Drain the rest of an oversized decoder line without retaining it.
                while raw and not raw.endswith(b"\n"):
                    raw = proc.stderr.readline(MAX_NRSC5_LINE + 1)
                continue
            if proc is not self.proc:
                break
            line = raw.decode("utf-8", errors="replace").rstrip()
            if self.args.debug_nrsc5:
                log("nrsc5[HD%d]:" % (self.program + 1), line)
            t = _TS.sub("", line.strip())
            ms = _RE_SIG_SERVICE.match(t)
            if ms:
                sig_prog = int(ms.group(2)) - 1 if ms.group(1).lower() == "audio" else None
                continue
            mc = _RE_SIG_DATA.match(t)
            if mc:
                if self.art and sig_prog is not None and sig_prog >= 0:
                    self.art.on_sig_port(int(mc.group(1), 16), sig_prog)
                continue
            upd = parse_nrsc5_line(line)
            if not upd:
                if self.art and self.art_diag < 20 and "HERE" in t:
                    self.art_diag += 1
                    log("HD: art: unparsed HERE line: " + t[:300])
                elif self.art and self.art_diag < 20 and re.search(r"\b(lot|xhdr|aas)\b", line, re.I):
                    self.art_diag += 1
                    log("HD: art: unrecognised nrsc5 line: " + line.strip())
                continue
            pi = upd.pop("program_info", None)
            if pi:
                self.state.add_program(*pi)      # the program list is the same from every process
            if upd.pop("lost_device", None):
                log("HD: nrsc5 reports lost device")
            lot_file = upd.pop("lot_file", None)
            xhdr = upd.pop("xhdr", None)
            here_image = upd.pop("here_image", None)
            if self.art:                         # this decoder's own art manager; it publishes only while active
                if lot_file:
                    self.art.on_lot(*lot_file)
                if xhdr is not None:
                    self.art.on_xhdr(*xhdr)
                if here_image is not None:
                    self.art.on_here_image(*here_image)
                if "title" in upd and upd["title"] != self.meta.get("title"):
                    self.art.on_title_change()
            if upd:
                self.meta.update(upd)
                if self.is_active(self):
                    self.state.update(**upd)


# ----------------------------------------------------------------------------
# Album art: nrsc5 saves received files (--dump-aas-files); we pick the right image
# ----------------------------------------------------------------------------
_JPEG, _PNG = b"\xff\xd8\xff", b"\x89PNG\r\n\x1a\n"
MIME_STATION_LOGO = "D9C72536"
MIME_PRIMARY_IMAGE = "BE4B7536"
MIME_HERE_IMAGE = "B7F03DFC"
MIME_HD_TMC = "EECB55B6"
MIME_JPEG = "1E653E9C"
MIME_PNG = "4F328CA0"
ART_MAX_BYTES = 300_000
MAX_CONTROL_LINE = 512 * 1024  # fits a 300 KB image after base64 encoding
MAX_CONTROL_CLIENTS = 32


def image_size(data):
    """(width, height) of a PNG/JPEG from its header, or None."""
    try:
        if data[:8] == _PNG and len(data) >= 24:
            return struct.unpack(">II", data[16:24])
        if data[:3] == _JPEG:
            i = 2
            while i + 9 < len(data):
                if data[i] != 0xFF:
                    i += 1
                    continue
                m = data[i + 1]
                if m in (0xD8, 0x01) or 0xD0 <= m <= 0xD7:
                    i += 2
                    continue
                if m in (0xC0, 0xC1, 0xC2, 0xC3, 0xC5, 0xC6, 0xC7, 0xC9, 0xCA, 0xCB, 0xCD, 0xCE, 0xCF):
                    h, w = struct.unpack(">HH", data[i + 5:i + 9])
                    return (w, h)
                i += 2 + struct.unpack(">H", data[i + 2:i + 4])[0]
    except (struct.error, IndexError):
        pass
    return None


# ----------------------------------------------------------------------------
# Traffic / weather maps. This station (and nrsc5 builds that print no "HERE Image" lines)
# delivers them as plain LOT files with recognisable names:
#   TMT_<id>_<a>_<b>_<yyyymmdd>_<hhmm>_<seq>.png   one tile of the traffic map (a 3x3 grid)
#   DWRO_<id>_rev02_<yyyymmdd>_<hhmm>_<seq>.png    weather radar overlay (a single image)
#   TMI_*.txt / DWRI_*.txt                         text metadata, ignored
# ----------------------------------------------------------------------------
_RE_TMT = re.compile(r"^TMT_[^_]+_(\d+)_(\d+)_(\d{8})_(\d{4})_", re.I)
_RE_DWRO = re.compile(r"^DWRO_.*?_(\d{8})_(\d{4})_", re.I)
MAP_OUT_MAX = 280_000            # keeps the base64 message well under the 512 KB control-line limit
MAP_TILE_SETS = 2                # how many recent tile sets to merge (new tiles replace old ones)


def png_decode(data):
    """Decode a non-interlaced PNG (8-bit, or 1/2/4-bit gray/palette) to an RGBA uint8 array, or None."""
    try:
        if data[:8] != _PNG:
            return None
        pos, idat, plte, trns, hdr = 8, [], None, None, None
        while pos + 8 <= len(data):
            ln, typ = struct.unpack(">I4s", data[pos:pos + 8])
            body = data[pos + 8:pos + 8 + ln]
            pos += 12 + ln
            if typ == b"IHDR":
                hdr = struct.unpack(">IIBBBBB", body)
            elif typ == b"PLTE":
                plte = np.frombuffer(body, np.uint8)[:len(body) // 3 * 3].reshape(-1, 3)
            elif typ == b"tRNS":
                trns = np.frombuffer(body, np.uint8)
            elif typ == b"IDAT":
                idat.append(body)
            elif typ == b"IEND":
                break
        if not hdr or not idat:
            return None
        w, h, bd, ct, _cm, _fm, il = hdr
        chans = {0: 1, 2: 3, 3: 1, 4: 2, 6: 4}.get(ct)
        if il != 0 or chans is None or bd not in (1, 2, 4, 8) or (bd < 8 and ct not in (0, 3)):
            return None
        if w <= 0 or h <= 0 or w * h > 4_000_000:
            return None
        bits = chans * bd
        stride = (w * bits + 7) // 8
        bpp = max(1, bits // 8)
        raw = zlib.decompress(b"".join(idat))
        if len(raw) < (stride + 1) * h:
            return None
        rows = np.zeros((h, stride), np.uint8)
        prev = bytearray(stride)
        for y in range(h):
            f = raw[y * (stride + 1)]
            line = bytearray(raw[y * (stride + 1) + 1:(y + 1) * (stride + 1)])
            if f == 1:
                for i in range(bpp, stride):
                    line[i] = (line[i] + line[i - bpp]) & 255
            elif f == 2:
                for i in range(stride):
                    line[i] = (line[i] + prev[i]) & 255
            elif f == 3:
                for i in range(stride):
                    left = line[i - bpp] if i >= bpp else 0
                    line[i] = (line[i] + ((left + prev[i]) >> 1)) & 255
            elif f == 4:
                for i in range(stride):
                    a = line[i - bpp] if i >= bpp else 0
                    b = prev[i]
                    c = prev[i - bpp] if i >= bpp else 0
                    p = a + b - c
                    pa, pb, pc = abs(p - a), abs(p - b), abs(p - c)
                    pr = a if (pa <= pb and pa <= pc) else (b if pb <= pc else c)
                    line[i] = (line[i] + pr) & 255
            elif f != 0:
                return None
            rows[y] = np.frombuffer(bytes(line), np.uint8)
            prev = line
        if bd == 8:
            px = rows[:, :w * chans].reshape(h, w, chans)
        else:
            vals = np.unpackbits(rows, axis=1)[:, :w * bd].reshape(h, w, bd)
            px = (vals * (1 << np.arange(bd - 1, -1, -1))).sum(axis=2).astype(np.uint8)[:, :, None]
        out = np.empty((h, w, 4), np.uint8)
        if ct == 6:
            out[:] = px
        elif ct == 2:
            out[:, :, :3] = px
            out[:, :, 3] = 255
        elif ct == 4:
            out[:, :, :3] = px[:, :, :1]
            out[:, :, 3] = px[:, :, 1]
        elif ct == 0:
            g = px[:, :, 0]
            if bd < 8:
                g = (g.astype(np.uint16) * 255 // ((1 << bd) - 1)).astype(np.uint8)
            out[:, :, 0] = out[:, :, 1] = out[:, :, 2] = g
            out[:, :, 3] = 255
        else:  # palette
            if plte is None:
                return None
            idx = np.minimum(px[:, :, 0], len(plte) - 1)
            out[:, :, :3] = plte[idx]
            alpha = np.full(len(plte), 255, np.uint8)
            if trns is not None:
                alpha[:min(len(trns), len(plte))] = trns[:len(plte)]
            out[:, :, 3] = alpha[idx]
        return out
    except (struct.error, zlib.error, ValueError, IndexError):
        return None


def png_encode(arr):
    """RGBA uint8 array -> PNG bytes."""
    h, w = arr.shape[:2]
    raw = b"".join(b"\x00" + arr[y].tobytes() for y in range(h))

    def chunk(t, d):
        return struct.pack(">I", len(d)) + t + d + struct.pack(">I", zlib.crc32(t + d) & 0xFFFFFFFF)
    return (_PNG + chunk(b"IHDR", struct.pack(">IIBBBBB", w, h, 8, 6, 0, 0, 0)) +
            chunk(b"IDAT", zlib.compress(raw, 6)) + chunk(b"IEND", b""))


def _seam_score(tiles, first_is_row):
    """Mean edge mismatch between neighbouring tiles for one orientation (lower = more continuous)."""
    diffs = []
    for (a, b), t in tiles.items():
        right = tiles.get((a, b + 1) if first_is_row else (a + 1, b))
        below = tiles.get((a + 1, b) if first_is_row else (a, b + 1))
        if right is not None and right.shape[0] == t.shape[0]:
            diffs.append(np.abs(t[:, -1, :].astype(int) - right[:, 0, :].astype(int)).mean())
        if below is not None and below.shape[1] == t.shape[1]:
            diffs.append(np.abs(t[-1, :, :].astype(int) - below[0, :, :].astype(int)).mean())
    return sum(diffs) / len(diffs) if diffs else None


def stitch_tiles(tiles):
    """tiles {(a, b): RGBA array} -> (RGBA mosaic, first_index_is_row, (score_rows, score_cols)).
    The file names carry two grid indices; which one is the row is not documented, so the
    orientation whose tile edges line up best wins (ties keep 'first index = row')."""
    s_row, s_col = _seam_score(tiles, True), _seam_score(tiles, False)
    first_is_row = not (s_row is not None and s_col is not None and s_col < s_row - 0.5)
    grid = {}
    for (a, b), t in tiles.items():
        grid[(a, b) if first_is_row else (b, a)] = t       # key = (row, col)
    rows = sorted({r for r, _ in grid})
    cols = sorted({c for _, c in grid})
    rh = {r: max(t.shape[0] for (rr, _), t in grid.items() if rr == r) for r in rows}
    cw = {c: max(t.shape[1] for (_, cc), t in grid.items() if cc == c) for c in cols}
    yoff, xoff, y, x = {}, {}, 0, 0
    for r in range(rows[0], rows[-1] + 1):
        yoff[r] = y
        y += rh.get(r, 0) or (max(rh.values()))
    for c in range(cols[0], cols[-1] + 1):
        xoff[c] = x
        x += cw.get(c, 0) or (max(cw.values()))
    canvas = np.zeros((y, x, 4), np.uint8)
    for (r, c), t in grid.items():
        canvas[yoff[r]:yoff[r] + t.shape[0], xoff[c]:xoff[c] + t.shape[1]] = t
    return canvas, first_is_row, (s_row, s_col)


def encode_map(arr):
    """PNG-encode a mosaic, halving its size until it fits MAP_OUT_MAX."""
    data = png_encode(arr)
    while len(data) > MAP_OUT_MAX and min(arr.shape[:2]) >= 64:
        h, w = (arr.shape[0] // 2) * 2, (arr.shape[1] // 2) * 2
        a = arr[:h, :w].astype(np.uint16)
        arr = ((a[0::2, 0::2] + a[1::2, 0::2] + a[0::2, 1::2] + a[1::2, 1::2]) // 4).astype(np.uint8)
        data = png_encode(arr)
    return data if len(data) <= MAP_OUT_MAX else None


class ArtManager:
    """Keep AAS image purposes separate: station logo, track cover, traffic map and weather radar."""

    def __init__(self, directory, publish):
        self.dir, self.publish = directory, publish
        self.lock = threading.Lock()
        self.gen = 0
        self.program = 0            # HD channel being decoded (0 = HD1; 0..7 = HD1..HD8)
        self.last_title = 0.0       # when the song/ad title last changed
        self._clear()

    def _clear(self):
        self.lots = {}              # lot -> (filename, file-mime, announced-size)
        self.xhdr = {}              # lot -> (purpose-mime, parameter)
        self.here_files = {}        # filename -> HERE map category
        self.logo_lots = set()      # unlabelled small images we decided are the station logo
        self.port_prog = {}         # data port -> HD channel it belongs to (from the station's service table)
        self.assets = {"logo": None, "track": None, "traffic": None, "radar": None}
        self.last_track = 0.0
        self.seen_len = {}
        self.tiles = {}             # traffic tile sets: stamp -> {(a, b): png bytes}
        self.radar_stamp = ""       # stamp of the newest radar image accepted
        self.compose_pending = False
        self.compose_seq = 0

    def reset(self):
        with self.lock:
            self.gen += 1
            had = dict(self.assets)
            self._clear()
        try:
            for f in os.listdir(self.dir):
                try:
                    os.remove(os.path.join(self.dir, f))
                except OSError:
                    pass
        except OSError:
            pass
        for kind, item in had.items():
            if item is not None:
                self.publish(kind, None, None, None)

    def on_lot(self, lot, name, mime, size, port=None):
        with self.lock:
            new = lot not in self.lots or self.lots[lot][0] != name
            self.lots[lot] = (name, mime, size, port)
            gen = self.gen
            mt = _RE_TMT.match(name or "")
            mr = None if mt else _RE_DWRO.match(name or "")
            if mr:
                stamp = mr.group(1) + "_" + mr.group(2)
                if stamp >= self.radar_stamp:
                    self.here_files[name] = "radar"
                    if new:
                        self.radar_stamp = stamp
                else:
                    mr = "old"
            kind = self._classify(lot)
            other = self._logo_other_program(lot)
            # a carousel re-send of an old file is not evidence of art for the *new* track
            if kind == "track" and new:
                self.last_track = time.time()
        if new:
            log("HD: art: station sent file lot=%d port=%s name=%s mime=%s size=%d -> %s"
                % (lot, ("%04X" % port) if port is not None else "?", name, mime or "?", size,
                   "traffic tile" if mt else ("image for HD%d, ignored" % (self.port_prog[port] + 1)) if (other and kind is None) else (kind or "pending purpose")))
        if mt:
            if new:
                self._tile_load(lot, name, (int(mt.group(1)), int(mt.group(2))),
                                mt.group(3) + "_" + mt.group(4), gen, 12)
            return
        if mr == "old":
            return              # a re-send of an older radar image than the one we already have
        if mr and not new:
            return
        if kind:
            self._schedule(lot, kind, gen, 0.1)
        # no purpose label: not guessed as a logo any more; it is used only if an XHDR label arrives later

    def on_sig_port(self, port, program):
        with self.lock:
            if self.port_prog.get(port) == program:
                return
            self.port_prog[port] = program
        log("HD: art: data port %04X belongs to HD%d" % (port, program + 1))
        self._recheck_logo()

    def _logo_other_program(self, lot):
        """True if this file arrived on a data port that belongs to a different HD channel.
        Caller holds self.lock."""
        info = self.lots.get(lot)
        port = info[3] if info and len(info) > 3 else None
        prog = self.port_prog.get(port) if port is not None else None
        return prog is not None and prog != self.program

    def _recheck_logo(self):
        """The service table can arrive after a logo/traffic image: drop one that belongs to another channel."""
        dropped = []
        with self.lock:
            for kind in ("logo",):
                item = self.assets[kind]
                if item is None:
                    continue
                try:
                    lot = int(item[0][1:])
                except ValueError:
                    continue
                if self._logo_other_program(lot):
                    self.assets[kind] = None
                    dropped.append(kind)
        for kind in dropped:
            self.publish(kind, None, None, None)

    def on_xhdr(self, parameter, purpose_mime, lot):
        purpose_mime = (purpose_mime or "").upper()
        if lot < 0:
            return
        with self.lock:
            self.xhdr[lot] = (purpose_mime, parameter)
            kind = self._classify(lot)
            gen, known = self.gen, lot in self.lots
            if kind == "track":
                self.last_track = time.time()
            was_guess = lot in self.logo_lots and kind == "track"
            drop_logo = False
            if was_guess:
                self.logo_lots.discard(lot)
                lg = self.assets["logo"]
                if lg is not None and lg[0] == "l%d" % lot:
                    self.assets["logo"] = None
                    drop_logo = True
        log("HD: art: XHDR mime=%s lot=%d -> %s" % (purpose_mime or "?", lot, kind))
        if drop_logo:
            log("HD: art: lot %d was song art, not the station logo - removed from logo" % lot)
            self.publish("logo", None, None, None)
        if known:
            self._schedule(lot, kind, gen, 0.1)

    def _tile_load(self, lot, name, idx, stamp, gen, tries):
        """Read one traffic tile once it is completely written, then queue a (debounced) re-stitch."""
        with self.lock:
            info = self.lots.get(lot)
            if gen != self.gen or not info or info[0] != name:
                return
        data = self._read(name)
        if data is not None and info[2] and len(data) != info[2]:
            data = None
        if data is None or data[:8] != _PNG:
            if tries > 0:
                t = threading.Timer(0.5, self._tile_load, (lot, name, idx, stamp, gen, tries - 1))
                t.daemon = True
                t.start()
            else:
                log("HD: art: traffic tile %s unavailable or not a PNG" % name)
            return
        with self.lock:
            if gen != self.gen:
                return
            self.tiles.setdefault(stamp, {})[idx] = data
            while len(self.tiles) > MAP_TILE_SETS:
                del self.tiles[min(self.tiles)]
            if self.compose_pending:
                return
            self.compose_pending = True
        t = threading.Timer(1.5, self._compose_traffic, (gen,))
        t.daemon = True
        t.start()

    def _compose_traffic(self, gen):
        with self.lock:
            self.compose_pending = False
            if gen != self.gen:
                return
            merged = {}
            for stamp in sorted(self.tiles):          # newer sets replace older tiles
                merged.update(self.tiles[stamp])
            latest = max(self.tiles) if self.tiles else ""
            self.compose_seq += 1
            seq = self.compose_seq
        decoded = {}
        for idx, data in merged.items():
            arr = png_decode(data)
            if arr is not None:
                decoded[idx] = arr
        if not decoded:
            log("HD: art: could not decode any traffic tile")
            return
        mosaic, first_is_row, scores = stitch_tiles(decoded)
        data = encode_map(mosaic)
        if data is None:
            log("HD: art: stitched traffic map too large to send")
            return
        log("HD: art: traffic map %dx%d from %d tile(s), set %s, first index = %s (seam %s)"
            % (mosaic.shape[1], mosaic.shape[0], len(decoded), latest, "row" if first_is_row else "column",
               "/".join("-" if s is None else "%.1f" % s for s in scores)))
        item = ("tc%d" % seq, "image/png", data)
        with self.lock:
            if gen != self.gen:
                return
            self.assets["traffic"] = item
        self.publish("traffic", item[0], item[1], item[2])

    def on_here_image(self, image_type, name):
        if _RE_TMT.match(name or ""):
            return              # traffic tiles are stitched by _tile_load/_compose_traffic
        # nrsc5 reports HERE/traffic image metadata separately from the LOT file.
        # Keep that classification keyed by filename so event order does not matter.
        # HERE images are maps, never a logo or cover. nrsc5 labels them TRAFFIC or WEATHER (radar).
        t = (image_type or "").upper()
        kind = "radar" if ("WEATHER" in t or "RADAR" in t) else "traffic"
        dropped = []
        with self.lock:
            if name not in self.here_files:
                log("HD: art: HERE %s image %s -> %s" % (t or "?", name, kind))
            self.here_files[name] = kind
            matches = [(lot, info) for lot, info in self.lots.items() if info[0] == name]
            gen = self.gen
            # the file may already be published under another slot (the generic HERE purpose hash
            # cannot tell traffic from radar): move it rather than show it twice
            for k in ("logo", "track", "traffic", "radar"):
                if k == kind:
                    continue
                item = self.assets[k]
                try:
                    ilot = int(item[0][1:]) if item else None
                except ValueError:
                    ilot = None
                if ilot is not None and any(lot == ilot for lot, _ in matches):
                    self.assets[k] = None
                    dropped.append(k)
        for k in dropped:
            self.publish(k, None, None, None)
        for lot, _ in matches:
            self._schedule(lot, kind, gen, 0.1)

    def _classify(self, lot):
        """What is this LOT file?  Caller holds self.lock.

        An ID3 XHDR frame announces the image for the *current track*. Its mime is
        usually just the file encoding (JPEG/PNG), so it must not be required to be a
        purpose hash. Station logo / traffic hashes still win when a station uses them;
        _load() verifies the bytes really are JPEG/PNG before anything is published."""
        name, fmime = (self.lots.get(lot) or (None, "", 0))[:2]
        xh = self.xhdr.get(lot)
        if name in self.here_files:      # nrsc5's TRAFFIC/WEATHER label is the most specific.
            return self.here_files[name]  # Maps are station-wide, so no per-HD-channel filtering.
        kind = (self._kind_for_purpose(xh[0]) if xh else None) or self._kind_for_purpose(fmime)
        if kind == "logo" and self._logo_other_program(lot):
            return None
        if kind:
            return kind
        # station logos are named like "SLWBPT$$010001.png" (SL + call letters + $$ ...) or contain "logo"
        if name and (re.match(r"SL[^$]*\$\$", name, re.I) or "logo" in name.lower()):
            return None if self._logo_other_program(lot) else "logo"
        if xh:
            return "track"
        if lot in self.logo_lots:
            return "logo"
        return None

    @staticmethod
    def _kind_for_purpose(purpose):
        return {MIME_STATION_LOGO: "logo", MIME_PRIMARY_IMAGE: "track",
                MIME_HERE_IMAGE: "traffic"}.get(purpose)

    def on_title_change(self):
        with self.lock:
            token, gen = time.time(), self.gen
            self.last_title = token
        t = threading.Timer(6.0, self._stale, (token, gen))
        t.daemon = True
        t.start()

    def _stale(self, token, gen):
        with self.lock:
            # The station repeats the old track's XHDR/LOT every second or so; only an
            # announcement that arrives with (right after) the new title counts as new art.
            if gen != self.gen or self.last_track >= token - 0.5:
                return
            had_track = self.assets["track"] is not None
            self.assets["track"] = None
        if had_track:
            self.publish("track", None, None, None)

    def _schedule(self, lot, kind, gen, delay, tries=8):
        t = threading.Timer(delay, self._load, (lot, kind, gen, tries))
        t.daemon = True
        t.start()

    def _read(self, name):
        best, best_m = None, -1.0
        try:
            for f in os.listdir(self.dir):
                if f == name or f.endswith("_" + name):
                    path = os.path.join(self.dir, f)
                    m = os.path.getmtime(path)
                    if m > best_m:
                        best, best_m = path, m
            if best is None:
                return None
            # nrsc5 receives untrusted over-the-air names. Only read regular files
            # from its private dump directory, and cap reads before allocating.
            if os.path.islink(best) or not os.path.isfile(best) or os.path.getsize(best) > ART_MAX_BYTES:
                return None
            with open(best, "rb") as fh:
                data = fh.read(ART_MAX_BYTES + 1)
                return data if len(data) <= ART_MAX_BYTES else None
        except OSError:
            return None

    def _load(self, lot, kind, gen, tries):
        with self.lock:
            info = self.lots.get(lot)
            if gen != self.gen or not info:
                return
        data = self._read(info[0])
        if data is not None and info[2] and len(data) != info[2]:
            stable = self.seen_len.get(lot) == len(data) and len(data) > 0
            self.seen_len[lot] = len(data)
            if not stable:
                data = None
        if data is None:
            if tries > 0:
                self._schedule(lot, kind, gen, 0.3, tries - 1)
            else:
                log("HD: art: lot %d (%s) never showed up in the dump folder" % (lot, info[0]))
            return
        mime = "image/jpeg" if data[:3] == _JPEG else "image/png" if data[:8] == _PNG else None
        if not mime or len(data) > ART_MAX_BYTES:
            log("HD: art: lot %d (%s) not usable: %s" % (
                lot, info[0], "too large (%d bytes)" % len(data) if mime else "not a JPEG/PNG (starts %r)" % data[:8]))
            return
        item = ("%s%d" % (kind[0], lot), mime, data)
        with self.lock:
            if gen != self.gen or self._classify(lot) != kind:
                return
            self.assets[kind] = item
        self.publish(kind, item[0], item[1], item[2])


# ----------------------------------------------------------------------------
# xdrd client link to rtl_xdrd (release / resume the dongle, follow tuning)
# ----------------------------------------------------------------------------
class XdrLink(threading.Thread):
    def __init__(self, host, port, password, on_line):
        super().__init__(daemon=True)
        self.host, self.port, self.password, self.on_line = host, port, password, on_line
        self.sock = None
        self.lock = threading.Lock()
        self.connected = False

    def send(self, line):
        with self.lock:
            if not self.sock:
                return False
            try:
                self.sock.sendall((line + "\n").encode())
                return True
            except OSError:
                return False

    def run(self):
        while True:
            try:
                s = socket.create_connection((self.host, self.port), timeout=5)
                f = s.makefile("rb")
                salt = f.readline().decode(errors="ignore").strip()
                s.sendall((hashlib.sha1((salt + self.password).encode()).hexdigest() + "\n").encode())
                s.settimeout(None)
                with self.lock:
                    self.sock = s
                self.connected = True
                log("HD: linked to rtl_xdrd at %s:%d" % (self.host, self.port))
                for raw in f:
                    line = raw.decode(errors="ignore").strip()
                    if line == "a0":
                        log("HD: rtl_xdrd rejected the password (use --xdr-password)")
                        break
                    if line:
                        self.on_line(line)
            except OSError:
                pass
            finally:
                self.connected = False
                with self.lock:
                    if self.sock:
                        try:
                            self.sock.close()
                        except OSError:
                            pass
                    self.sock = None
            time.sleep(3)


# ----------------------------------------------------------------------------
# The receiver: one worker thread owns every state transition
# ----------------------------------------------------------------------------
class HdReceiver:
    def __init__(self, args):
        self.args = args
        self.state = State(int(round(args.freq * 1000)), args.program)
        self.cmds = queue.Queue()
        self.art_msgs = {}         # latest independent image per AAS purpose
        self.art_cb = None         # set by ControlServer
        self.art_base = None       # each decoder gets its own sub-directory + ArtManager under here
        self.art_lock = threading.Lock()
        self.slot_art = {}         # program -> {asset kind: art message}; what each decoder has found so far
        self.epoch = 0             # bumps whenever all decoders are torn down; ignores late art from the old ones
        self.logo_dir = None       # HD1 station logos are written here while the HD server runs
        self.logo_files = {}       # station kHz -> path of the logo file we wrote for it
        self.logo_ident = {}       # station kHz -> (station name, fcc id) the logo was received from
        self.logo_shown = None     # (kHz, epoch) the cached logo was already sent for
        self.logo_lock = threading.Lock()
        self.logo_made_dir = False
        if not getattr(args, "no_art", False):
            self._init_logo_dir(getattr(args, "logo_dir", None))
            atexit.register(self.cleanup_logos)
            self.art_base = tempfile.mkdtemp(prefix="hdart_")
            log("HD: art: saving received files to " + self.art_base)
            atexit.register(shutil.rmtree, self.art_base, True)
        self.iq_q = queue.Queue(maxsize=40)
        self.analog_iq_q = queue.Queue(maxsize=40)
        self.analog_rds = AnalogRds(self.state.update)
        self.analog = AnalogDemod(self.analog_rds, getattr(args, "deemph", 75), True)
        self.analog_buf = np.zeros(0, dtype=np.complex64)
        self.hd_lo = np.tile(np.array([1, 1j, -1, -1j], dtype=np.complex64), IQ_BLOCK // 4)
        self.hd_phase = 0
        self.feed_lock = threading.Lock()
        self.decoders = {}         # program -> running Decoder (guarded by feed_lock)
        self.prewarm = not getattr(args, "no_prewarm", False)
        self.prewarmed = set()     # programs already pre-started for this station (so a crashing one isn't respawned forever)
        self.last_prewarm = 0.0
        self.max_decoders = max(1, int(getattr(args, "max_decoders", MAX_PROGRAM + 1)))
        self.audio_mode = "auto"
        self.last_digital_audio = 0.0
        self.last_analog_audio = 0.0
        self.blend_lock = threading.Lock()
        self.hd_stable_since = None   # (diagnostic) when HD audio last became continuous
        self.an_hist = _Hist(int(FS_AUD * 20))   # recent analog audio (the live reference)
        self.hd_hist = _Hist(int(FS_AUD * 20))   # recent HD audio, buffered ahead of the play point
        self.hd_lost_at = None        # HD index where audio was lost; set until the resync starts
        self.hd_fresh_from = 0        # HD index of the first audio usable for the new measurement
        self.hd_zero_n = 0            # length of the current run of silent HD samples
        self.hd_mode = "live"         # live | play | hold | catch
        self.hd_P = 0                 # analog sample index at the play point
        self.hd_delta = 0             # analog index a  <->  HD index a + hd_delta (same content)
        self.hd_delta_ok = False      # alignment measured and validated
        self.hd_meas = []             # recent (delta, correlation) measurements
        self.hd_b = 0.0               # blend: 0 = analog, 1 = HD
        self.hd_t = 0.0               # analog fade-in progress after a hold
        self.hd_hold_since = 0.0
        self.hd_next_measure = 0.0
        self.hd_drift = 0
        self.hd_gain = 1.0            # applied to HD so it is as loud as the analog
        self.hd_gain_target = 1.0
        self.hd_weak_until = 0.0      # low MER: no HD before this time
        self.audio = None if args.no_audio else AudioOut(args.audio_device)
        self.volume = 100
        self.source = (FileSource if args.iq_file else RtlSource)(args, self._on_iq)
        # gain: "auto" = software auto-gain loop, a number = fixed tuner gain in dB
        try:
            self.gain_db = float(args.gain)
            self.gain_mode = "manual"
        except ValueError:
            self.gain_db = AUTO_START_DB
            self.gain_mode = "auto"
        self.last_gain_eval = 0.0
        self.up_hold_until = 0.0
        self.state.update(gain_mode=self.gain_mode, gains=list(DEFAULT_GAINS),
                          gain_supported=self.source.supports_gain)
        self.state.update(gain_db=self._snap(self.gain_db))
        self.gain_db = self.state.get("gain_db")
        self.enabled = False
        self.pending_tune = None   # (khz, due_time) - debounce webserver tuning
        self.last_restart = 0.0
        self.hd_timeout = float(getattr(args, "hd_timeout", 30.0))  # seconds without HD sync before giving up (0 = never)
        self.unsynced_since = None
        self.link = None
        if not args.no_xdr_link:
            self.link = XdrLink(args.xdr_host, args.xdr_port, args.xdr_password, self._on_xdr_line)
            self.link.start()
        threading.Thread(target=self._feeder, daemon=True, name="hd-iq-feeder").start()
        threading.Thread(target=self._analog_feeder, daemon=True, name="fm-demod").start()
        threading.Thread(target=self._worker, daemon=True).start()

    # ---- public (thread-safe) ----
    def command(self, c):
        self.cmds.put(c)

    # ---- callbacks from other threads ----
    def _art_publisher(self, program, epoch, khz=None):
        """publish() callback for one decoder's ArtManager.  Its images are cached per program and
        only sent on to the plugin while that program is the one being listened to."""
        def publish(kind, art_id, mime, data):
            if art_id:
                obj = {"type": "art", "asset_kind": kind, "id": art_id, "mime": mime,
                       "b64": base64.b64encode(data).decode("ascii")}
            else:
                obj = {"type": "art", "asset_kind": kind, "id": ""}
            with self.art_lock:
                if epoch != self.epoch:
                    return                      # belongs to decoders that have since been torn down
                if kind == "logo" and program in LOGO_PROGRAMS:
                    self._save_logo(khz if khz is not None else self.state.get("freq_khz"),
                                    program, art_id, mime, data)
                cache = self.slot_art.setdefault(program, {})
                if art_id:
                    cache[kind] = obj
                else:
                    cache.pop(kind, None)
                live = program == self.state.get("program")
            if live:
                self._send_art(kind, obj)
        return publish

    # ---- station logo files (HD1 only, exist only while this program runs) ----
    def _init_logo_dir(self, path):
        path = os.path.abspath(path or os.path.join(os.path.dirname(os.path.abspath(__file__)), "station_logos"))
        try:
            if not os.path.isdir(path):
                os.makedirs(path)
                self.logo_made_dir = True
            self.logo_dir = path
            # leftovers from a run that was killed hard (power loss, kill -9)
            for f in os.listdir(path):
                if f.startswith(LOGO_PREFIX):
                    try:
                        os.remove(os.path.join(path, f))
                    except OSError:
                        pass
            log("HD: logos: saving HD1 station logos to " + path)
        except OSError as e:
            self.logo_dir = None
            log("HD: logos: cannot use %s (%s) - logos will not be saved" % (path, e))

    def _remove_logo(self, khz):
        path = self.logo_files.pop(khz, None)
        if path:
            try:
                os.remove(path)
            except OSError:
                pass

    def _save_logo(self, khz, program, art_id, mime, data):
        """Remember the HD1 logo of the station on `khz`.  Files stay (so the logo can pop up the next
        time you tune back) until the server exits; a cleared logo does NOT delete the cached file."""
        if not self.logo_dir or not art_id or not data:
            return
        with self.logo_lock:
            old = self.logo_files.get(khz)
            ext = "jpg" if mime == "image/jpeg" else "png"
            path = os.path.join(self.logo_dir, "%s%.1f_HD%d.%s" % (LOGO_PREFIX, khz / 1000.0, program + 1, ext))
            try:
                tmp = path + ".tmp"
                with open(tmp, "wb") as fh:
                    fh.write(data)
                os.replace(tmp, path)
            except OSError as e:
                log("HD: logos: could not save %s (%s)" % (path, e))
                return
            if old and old != path:
                self._remove_logo(khz)
            name, fcc = self._ident()
            o_name, o_fcc = self.logo_ident.get(khz, ("", None))
            self.logo_ident[khz] = (name or o_name, fcc if fcc is not None else o_fcc)
            if old != path:
                log("HD: logos: cached %.1f MHz HD%d logo (%s)" % (khz / 1000.0, program + 1, os.path.basename(path)))
            self.logo_files[khz] = path

    def _ident(self):
        """What the decoder currently says the station is: (name, fcc id)."""
        return ((self.state.get("station") or "").strip().upper(), self.state.get("fcc_id"))

    def _logo_confirmed(self, khz):
        """True when the station now locked is the one this cached logo came from.
        fcc id is compared when both sides have one, otherwise the station name."""
        saved = self.logo_ident.get(khz)
        if not saved:
            return False
        name, fcc = self._ident()
        s_name, s_fcc = saved
        if fcc is not None and s_fcc is not None:
            return fcc == s_fcc
        return bool(name) and bool(s_name) and name == s_name

    def _drop_cached_logo(self):
        """A logo we injected from the cache is not owned by any ArtManager, so nothing else would
        ever clear it - remove it ourselves when the station or decoders change."""
        live = self.art_msgs.get("logo")
        if live and str(live.get("id", "")).startswith("c"):
            self.logo_shown = None
            self._send_art("logo", {"type": "art", "asset_kind": "logo", "id": ""})

    def _maybe_show_cached_logo(self):
        """Called from the worker tick. The cached logo is only shown once HD has locked and the
        station has identified itself as the same one the logo was saved from."""
        khz = self.state.get("freq_khz")
        live = self.art_msgs.get("logo")
        if live and str(live.get("id", "")).startswith("c") and (
                live["id"] != "c%d" % khz or self.state.get("program") not in LOGO_PROGRAMS):
            self._drop_cached_logo()          # cached logo of another station / program
            live = None
        if not self.logo_dir or self.state.get("program") not in LOGO_PROGRAMS:
            return
        if live and str(live.get("id", "")).startswith("l") and self.state.get("synced"):
            # a real logo just came in from this station: complete the saved identity if the name
            # or fcc id was not known yet when the file was written
            name, fcc = self._ident()
            with self.logo_lock:
                if khz in self.logo_files:
                    o_name, o_fcc = self.logo_ident.get(khz, ("", None))
                    self.logo_ident[khz] = (name or o_name, fcc if fcc is not None else o_fcc)
        key = (khz, self.epoch)
        if "logo" in self.art_msgs or not self.state.get("synced"):
            return
        with self.logo_lock:
            if khz not in self.logo_files:
                return
            if not self._logo_confirmed(khz):
                return
        obj = self._cached_logo(self.state.get("program"))
        if obj:
            self.logo_shown = key
            log("HD: logos: station confirmed, showing cached %.1f MHz logo" % (khz / 1000.0))
            self._send_art("logo", obj)

    def _cached_logo(self, program):
        """Art message for the cached logo of the current station, or None."""
        if program not in LOGO_PROGRAMS or not self.logo_dir:
            return None
        khz = self.state.get("freq_khz")
        with self.logo_lock:
            path = self.logo_files.get(khz)
        if not path:
            return None
        try:
            with open(path, "rb") as fh:
                data = fh.read(ART_MAX_BYTES + 1)
        except OSError:
            return None
        if not data or len(data) > ART_MAX_BYTES:
            return None
        mime = "image/jpeg" if data[:3] == _JPEG else "image/png" if data[:8] == _PNG else None
        if not mime:
            return None
        return {"type": "art", "asset_kind": "logo", "id": "c%d" % khz, "mime": mime,
                "b64": base64.b64encode(data).decode("ascii")}

    def cleanup_logos(self):
        """Delete every cached logo file (called on shutdown / Ctrl+C / exit)."""
        with self.logo_lock:
            for khz in list(self.logo_files):
                self._remove_logo(khz)
            self.logo_ident.clear()
            if self.logo_dir:
                try:
                    for f in os.listdir(self.logo_dir):
                        if f.startswith(LOGO_PREFIX):
                            os.remove(os.path.join(self.logo_dir, f))
                    if self.logo_made_dir:
                        os.rmdir(self.logo_dir)     # only if we created it and it is now empty
                except OSError:
                    pass

    def _send_art(self, kind, obj):
        if obj.get("id") and self.art_msgs.get(kind, {}).get("id") == obj["id"]:
            return          # the page already shows exactly this image; re-sending only makes it reload
        if not obj.get("id") and kind not in self.art_msgs:
            return          # nothing to clear
        if obj.get("id"):
            log("HD: %s image %s (%d bytes)" % (kind, obj["id"], len(obj.get("b64", "")) * 3 // 4))
            self.art_msgs[kind] = obj
        else:
            self.art_msgs.pop(kind, None)
        self.state.update(art_ids={k: v.get("id", "") for k, v in self.art_msgs.items()})
        if self.art_cb:
            self.art_cb(obj)

    def _swap_art(self, program):
        """Show the images the newly selected program has already collected, clear the rest."""
        with self.art_lock:
            new = dict(self.slot_art.get(program, {}))
        if "logo" not in new and program in LOGO_PROGRAMS and self.state.get("synced"):
            khz = self.state.get("freq_khz")
            with self.logo_lock:
                ok = khz in self.logo_files and self._logo_confirmed(khz)
            cached = self._cached_logo(program) if ok else None
            if cached:
                new["logo"] = cached        # back on HD1 of a locked, confirmed station: no waiting
        for kind in [k for k in self.art_msgs if k not in new]:
            self._send_art(kind, {"type": "art", "asset_kind": kind, "id": ""})
        for kind, obj in new.items():
            if self.art_msgs.get(kind, {}).get("id") != obj["id"]:
                self._send_art(kind, obj)

    def _on_iq(self, data):
        try:
            self.iq_q.put_nowait(data)
        except queue.Full:
            pass  # decoder too slow; drop an old IQ block rather than stall USB reads
        try:
            self.analog_iq_q.put_nowait(data)
        except queue.Full:
            pass  # analog decoder keeps up independently; skip if the host is overloaded

    def _is_active(self, dec):
        return dec.program == self.state.get("program")

    def _reset_blend(self):
        with self.blend_lock:
            self.hd_stable_since = None
            self.hd_mode = "live"
            self.hd_b = 0.0
            self.hd_t = 0.0
            self.hd_delta_ok = False
            self.hd_meas = []
            self.hd_lost_at = None
            self.hd_zero_n = 0
            self.hd_weak_until = 0.0
            self.hd_drift = 0
            self.hd_next_measure = 0.0
            self.hd_hist.clear()
            self.an_hist.clear()

    def _hd1_auto(self):
        # Analog FM only carries the main program, so the blend only exists on HD1 in auto mode.
        return self.audio_mode == "auto" and self.state.get("program") == 0

    def _playing(self):
        """What the listener is hearing right now, for the web page's indicator."""
        if self.audio_mode == "analog":
            return "analog"
        if self._hd1_auto():
            return "hd" if self.hd_mode == "play" and self.hd_b >= 0.5 else "analog"
        return "hd" if self.state.get("audio") else ""

    def _acquiring(self, now):
        """True while a usable HD signal is syncing up but is not what the listener hears yet."""
        mer = self._mer()
        if not self.state.get("synced") or mer is None or mer < HD_MER_MIN:
            return False
        if self.audio_mode == "analog" or self._playing() == "hd":
            return False
        return not (self._hd1_auto() and now < self.hd_weak_until)

    def _mer(self):
        """Average MER of the two sidebands, as shown on the web page, or None."""
        values = [v for v in (self.state.get("mer_lo"), self.state.get("mer_hi")) if v is not None]
        return sum(values) / len(values) if values else None

    def _weak_signal(self, now):
        """True while MER is below the limit, and until it has been good again for HD_STABLE_SECS."""
        mer = self._mer()
        if mer is not None and mer < HD_MER_MIN:
            if now >= self.hd_weak_until:
                log("HD: MER %.1f dB, staying on analog until the signal is stable" % mer)
            self.hd_weak_until = now + HD_STABLE_SECS
        return now < self.hd_weak_until

    def _hd_window(self, hp, now):
        """Look at the buffered HD audio around play point hp (an HD sample index).
        Returns (clean samples behind hp, clean samples ahead of hp up to the next hole / end of data)."""
        vs = self.hd_hist.valid_start()
        behind, ahead = hp - vs, float("inf")
        if self.hd_lost_at is not None:
            ahead = self.hd_lost_at - hp                    # the old offset is only good up to the loss
        if now - self.last_digital_audio > HD_DROP_SECS:
            ahead = min(ahead, self.hd_hist.end - hp)       # decoder went quiet: the data just ends
        if ahead <= 0:
            return 0, 0
        return max(behind, 0), ahead

    def _mark_loss(self, start, resume):
        """HD audio was lost at HD index `start`; audio from `resume` on needs a new measurement."""
        if not self.hd_delta_ok:
            self.hd_hist.base = max(self.hd_hist.base, resume)   # nothing aligned yet: just start over
            self.hd_meas = []
            return
        if self.hd_lost_at is None:
            mer = self._mer()
            log("HD: audio lost, will resync (MER %s)" % ("unknown" if mer is None else "%.1f dB" % mer))
            self.hd_lost_at, self.hd_fresh_from = start, resume
        else:
            self.hd_lost_at = min(self.hd_lost_at, start)
            self.hd_fresh_from = max(self.hd_fresh_from, resume)

    def _start_resync(self):
        """Throw the old offset away (called once HD is no longer audible)."""
        self.hd_hist.base = max(self.hd_hist.base, self.hd_fresh_from)
        self.hd_lost_at = None
        self.hd_delta_ok, self.hd_meas, self.hd_drift = False, [], 0
        self.hd_next_measure = 0.0
        if self.hd_mode in ("play", "hold"):
            lag = self.an_hist.end - self.hd_P
            self.hd_mode = "catch" if lag > int(0.05 * FS_AUD) else "live"
            self.hd_t = 0.0
        self.hd_b = 0.0

    def _out(self, x, mono):
        x = np.clip(x * (self.volume / 100.0), -1, 1).astype(np.float32)
        self.audio.put(x.mean(axis=1) if mono else x)

    def _on_pcm(self, dec, pcm):
        now = time.time()
        gap = now - self.last_digital_audio
        self.last_digital_audio = now
        with self.blend_lock:
            if not self.state.get("synced"):
                self.hd_stable_since = None
            elif gap > HD_DROP_SECS or self.hd_stable_since is None:
                self.hd_stable_since = now
            if gap > HD_DROP_SECS and self.hd_hist.end > self.hd_hist.base:
                self._mark_loss(self.hd_hist.end, self.hd_hist.end)
            start = self.hd_hist.end
            self.hd_hist.push(pcm)
            # a decoder can also hide a loss by sending silence, with no gap in the data
            recent = self.an_hist.get(self.an_hist.end - len(pcm), len(pcm))
            if np.max(np.abs(pcm)) >= 1e-4:
                self.hd_zero_n = 0
            elif self.hd_zero_n or (recent is not None and np.max(np.abs(recent)) > 0.01):
                self.hd_zero_n += len(pcm)
                if self.hd_zero_n >= HD_SILENT_SECS * FS_AUD:
                    self._mark_loss(self.hd_hist.end - self.hd_zero_n, self.hd_hist.end)
            if not (self.audio and self.enabled and self.audio_mode != "analog"):
                return
            if not self._hd1_auto():
                self.hd_mode = "live"               # HD2-HD4 / forced digital: play straight away
                self.hd_b = 0.0
                self._out(pcm, False)
            # on HD1 auto the analog clock plays the buffered HD audio in (see _on_analog_pcm)

    def _measure(self, now, fs):
        """Run one alignment measurement and update hd_delta / hd_delta_ok.  Returns True on a fresh result."""
        need = int(HD_STABLE_SECS * fs)
        if any(h.end - h.valid_start() < need for h in (self.an_hist, self.hd_hist)):
            return False        # too little audio since the reset to trust a match
        res = measure_hd_delta(self.an_hist, self.hd_hist, HD_STABLE_SECS, fs)
        if res is None:
            return False
        self.hd_meas = (self.hd_meas + [res])[-3:]
        if len(self.hd_meas) >= 2 and abs(self.hd_meas[-1][0] - self.hd_meas[-2][0]) <= HD_MEAS_TOL:
            d = int(np.median([m[0] for m in self.hd_meas]))
            if not self.hd_delta_ok:
                lead = (self.an_hist.end - (self.hd_hist.end - d)) / fs     # >0: HD behind analog
                log("HD: aligned with analog (HD is %.2f s %s analog, match %.2f)"
                    % (abs(lead), "behind" if lead > 0 else "ahead of", res[1]))
            g = level_ratio(self.an_hist, self.hd_hist, d, need)
            if g is not None:
                self.hd_gain_target = g
                if self.hd_b <= 0.0:
                    self.hd_gain = g            # not audible yet: set it straight away
                if not self.hd_delta_ok:
                    log("HD: level matched to analog (%+.1f dB)" % (20 * np.log10(g)))
                    n = min(need, self.an_hist.end - self.an_hist.valid_start())
                    a = self.an_hist.get(self.an_hist.end - n, n)
                    h = self.hd_hist.get(self.hd_hist.end - n, n)
                    if a is not None and h is not None:
                        log("HD: stereo width: analog %.0f dB, HD %.0f dB (-60 = mono)"
                            % (stereo_width(a), stereo_width(h)))
                    a0 = min(self.an_hist.end, self.hd_hist.end - d) - n
                    a, h = self.an_hist.get(a0, n), self.hd_hist.get(a0 + d, n)     # the same moment in both
                    if a is not None and h is not None:
                        log("HD: stereo match %.2f (1 = same, 0 = unrelated, -1 = left/right reversed)"
                            % side_match(a, h))
            self.hd_delta, self.hd_delta_ok = d, True
        return True

    def _on_analog_pcm(self, pcm):
        now = time.time()
        self.last_analog_audio = now
        mono = pcm.ndim == 1
        with self.blend_lock:
            self.an_hist.push(pcm)
            n = len(pcm)
            if not (self.audio and self.enabled) or n == 0:
                return
            st = pcm if not mono else np.stack((pcm, pcm), axis=1)
            if self.audio_mode == "analog":
                self._out(st, mono)
                return
            if self.audio_mode != "auto" or self.state.get("program") != 0:
                return       # HD2-HD4 (or forced digital): a lost HD signal stays silent
            fs = float(FS_AUD)
            flowing = bool(self.state.get("synced")) and now - self.last_digital_audio <= HD_DROP_SECS
            stable_n = int(HD_STABLE_SECS * fs)
            if self.hd_delta_ok and not flowing:        # lost sync, or the decoder stopped sending
                self._mark_loss(self.hd_hist.end, self.hd_hist.end)
            if self.hd_lost_at is not None and (self.hd_mode != "play" or self.hd_b <= 0.0):
                self._start_resync()
            mode = self.hd_mode
            weak = self._weak_signal(now)

            # --- keep the alignment measurement fresh (only trusted ahead of the blend, checked while playing)
            if flowing and now >= self.hd_next_measure:
                if not self.hd_delta_ok:
                    self.hd_next_measure = now + 1.0
                    self._measure(now, fs)
                elif mode != "play" or self.hd_b < 0.01:
                    self.hd_next_measure = now + 5.0
                    old = self.hd_delta
                    if self._measure(now, fs) and abs(self.hd_delta - old) > HD_MEAS_TOL:
                        log("HD: alignment moved %+.3f s" % ((self.hd_delta - old) / fs))
                else:
                    # audible: only verify; a real drift means blend out and redo the alignment
                    self.hd_next_measure = now + 5.0
                    res = measure_hd_delta(self.an_hist, self.hd_hist, HD_STABLE_SECS, fs)
                    g = level_ratio(self.an_hist, self.hd_hist, self.hd_delta, stable_n)
                    if g is not None:           # follow slow level changes while HD is playing
                        self.hd_gain_target = 0.7 * self.hd_gain_target + 0.3 * g
                    if res is not None and res[1] >= 0.6 and abs(res[0] - self.hd_delta) > 0.1 * fs:
                        self.hd_drift += 1
                        if self.hd_drift >= 2:
                            log("HD: alignment drifted, blending out to re-measure")
                            self.hd_delta_ok, self.hd_meas, self.hd_drift = False, [], 0
                    else:
                        self.hd_drift = 0

            # --- hold: analog is playing from a play point that lags live (only when HD ran behind analog)
            if mode == "hold":
                a = self.an_hist.get(self.hd_P, n)
                if a is None:
                    mode = self.hd_mode = "live"
                else:
                    hp = self.hd_P + self.hd_delta
                    behind, ahead = self._hd_window(hp, now)
                    if self.hd_delta_ok and flowing and not weak and behind >= stable_n and ahead >= fs * (HD_FADEOUT_SECS + 1.0):
                        self.hd_b = 0.0
                        mode = self.hd_mode = "play"
                    else:
                        if self.hd_t < 1.0:
                            w = np.clip(self.hd_t + np.arange(1, n + 1) / (fs * HD_FALLBACK_FADE), 0.0, 1.0)[:, None]
                            a = a * w
                            self.hd_t = float(w[-1, 0])
                        self.hd_P += n
                        if self.an_hist.end - self.hd_P <= int(0.05 * fs):
                            self.hd_mode = "live"
                        elif now - self.hd_hold_since >= HD_HOLD_SECS:
                            self.hd_mode, self.hd_t = "catch", 0.0
                        self._out(a, mono)
                        return

            if mode == "catch":
                a = self.an_hist.get(self.hd_P, n)
                if a is None:
                    mode = self.hd_mode = "live"
                else:
                    t = np.clip(self.hd_t + np.arange(1, n + 1) / (fs * HD_CATCH_SECS), 0.0, 1.0)[:, None]
                    self.hd_t = float(t[-1, 0])
                    self.hd_P += n
                    if self.hd_t >= 1.0:
                        self.hd_mode = "live"
                    self._out(a * (1 - t) + st * t, mono)
                    return

            # --- live: analog only; start the blend when the HD audio is aligned and clean
            if mode == "live":
                self.hd_b = 0.0
                if self.hd_delta_ok and flowing and not weak:
                    margin = int(0.15 * fs)
                    p0 = min(self.an_hist.end - n, self.hd_hist.end - self.hd_delta - margin)
                    behind, ahead = self._hd_window(p0 + self.hd_delta, now)
                    if (behind >= stable_n and ahead >= fs * (HD_FADEOUT_SECS + 1.0)
                            and self.an_hist.get(p0, n) is not None):
                        self.hd_P = p0
                        mode = self.hd_mode = "play"
                        log("HD: clean and aligned, fading in HD (analog %.2f s ahead of play point)"
                            % ((self.an_hist.end - n - p0) / fs))
                if mode == "live":
                    self._out(st, mono)
                    return

            # --- play: analog/HD mix at the play point; HD fades out BEFORE a hole reaches the output
            a = self.an_hist.get(self.hd_P, n)
            hp = self.hd_P + self.hd_delta
            h = self.hd_hist.get(hp, n) if a is not None else None
            if a is None or h is None:
                # buffer ran dry / history lost: emergency fall back to analog
                if self.hd_b > 0.0:
                    log("HD: buffer ran dry, back to analog")
                self.hd_b = 0.0
                self.hd_t = 0.0
                if a is not None and self.an_hist.end - (self.hd_P + n) > int(0.05 * fs):
                    self.hd_P += n
                    self.hd_hold_since, self.hd_mode = now, "hold"
                    self._out(a, mono)
                else:
                    self.hd_mode = "live"
                    self._out(st, mono)
                return
            behind, ahead = self._hd_window(hp, now)
            k = np.arange(1, n + 1)
            rise, fall = 1.0 / (fs * HD_FADE_SECS), 1.0 / (fs * HD_FADEOUT_SECS)
            bmax = np.clip((ahead - k + 1) * fall, 0.0, 1.0) if np.isfinite(ahead) else np.ones(n)
            if self.hd_b <= 0.0:
                want = (self.hd_delta_ok and behind >= stable_n and ahead >= fs * (HD_FADEOUT_SECS + 1.0))
            else:
                want = self.hd_delta_ok and ahead > 0
            want = want and not weak
            if want:
                b = np.minimum(self.hd_b + rise * k, bmax)
            else:
                b = np.minimum(np.maximum(self.hd_b - fall * k, 0.0), bmax)
            was = self.hd_b
            self.hd_b = float(b[-1])
            step = k * (0.25 / fs)                              # glide to a new level, no jumps
            gain = self.hd_gain + np.clip(self.hd_gain_target - self.hd_gain, -step, step)
            self.hd_gain = float(gain[-1])
            h = soft_limit(h * gain[:, None])
            out = blend(a, h, b)
            self.hd_P += n
            if self.hd_b <= 0.0 and not want:
                if was > 0.0:
                    log("HD: blended out to analog (%s)" % ("low MER" if weak else "HD hole ahead" if ahead < fs * 2 else "alignment lost"))
                if self.an_hist.end - self.hd_P > int(0.05 * fs):
                    self.hd_hold_since, self.hd_t, self.hd_mode = now, 1.0, "hold"
                else:
                    self.hd_mode = "live"
            self._out(out, mono and was <= 0.0 and self.hd_b <= 0.0)   # don't fold stereo HD to mono

    def _on_xdr_line(self, line):
        c, arg = line[0], line[1:]
        try:
            if c == "T":
                self.cmds.put({"cmd": "xdr_tune", "khz": int(float(arg))})
            elif c == "Y":
                self.volume = max(0, min(100, int(float(arg))))
                self.state.update(volume=self.volume)
            elif line == "OK" and self.enabled:
                # a client sent 'x' -> rtl_xdrd is about to reopen the dongle; tell it to stand down
                self.link.send("X")
        except ValueError:
            pass

    def _hd_convert(self, data):
        # The RF stream is centered 384 kHz above the station for the FM
        # demodulator's DC-notch strategy. Shift the HD copy back to carrier,
        # then convert it to the fixed input rate expected by nrsc5.
        shifted = data * self.hd_lo[(np.arange(len(data)) + self.hd_phase) & 3]
        self.hd_phase = (self.hd_phase + len(data)) & 3
        hd = signal.resample_poly(shifted, HD_RESAMPLE_UP, HD_RESAMPLE_DOWN)
        out = np.empty(hd.size * 2, dtype=np.uint8)
        out[0::2] = np.clip(hd.real * 127.5 + 128.0, 0, 255)
        out[1::2] = np.clip(hd.imag * 127.5 + 128.0, 0, 255)
        return out.tobytes()

    def _feeder(self):
        while True:
            chunk = self._hd_convert(self.iq_q.get())
            with self.feed_lock:
                for dec in self.decoders.values():
                    dec.feed(chunk)          # just queues it; each decoder has its own writer thread

    def _analog_feeder(self):
        last_error = ""
        while True:
            data = self.analog_iq_q.get()
            self.analog_buf = np.concatenate((self.analog_buf, data))
            while len(self.analog_buf) >= FM_BLOCK:
                block, self.analog_buf = self.analog_buf[:FM_BLOCK], self.analog_buf[FM_BLOCK:]
                try:
                    pcm, _power, stereo = self.analog.process(block)
                    self.state.update(analog_stereo=bool(stereo))
                    self._on_analog_pcm(pcm)
                    if last_error:
                        log("HD: analog FM demod recovered")
                        last_error = ""
                except Exception as e:  # keep the IQ worker alive after a bad block
                    message = str(e)
                    if message != last_error:
                        log("HD: analog FM demod error:", message)
                        last_error = message
                    self.analog.reset_rds()

    # ---- worker ----
    def _worker(self):
        while True:
            try:
                c = self.cmds.get(timeout=0.1)
            except queue.Empty:
                c = None
            try:
                if c:
                    self._handle(c)
                self._tick()
            except Exception as e:  # noqa: BLE001 - never let the worker die
                log("HD: error:", e)
                if self.enabled:
                    self._disable(error=str(e))

    def _handle(self, c):
        k = c.get("cmd")
        if k == "enable":
            khz, prog = c.get("khz"), c.get("program")
            new_station = False
            if isinstance(khz, (int, float)) and 64000 <= khz <= 110000:
                new_station = int(khz) != self.state.get("freq_khz")
                self.state.update(freq_khz=int(khz))
            if new_station:
                self.state.update(program=0)          # a different station always starts on HD1
            elif isinstance(prog, int) and 0 <= prog <= MAX_PROGRAM:
                self.state.update(program=prog)
            if self.enabled:
                if new_station:
                    self._restart_decoder()
                else:
                    self._select_program()
            else:
                self._enable()
        elif k == "disable":
            self._disable()
        elif k == "program":
            n = c.get("n")
            if isinstance(n, int) and 0 <= n <= MAX_PROGRAM and n != self.state.get("program"):
                self.state.update(program=n)
                if self.enabled:
                    self._select_program()
        elif k == "tune":
            khz = c.get("khz")
            if isinstance(khz, (int, float)) and 64000 <= khz <= 110000:
                self._retune(int(khz))
        elif k == "gain":
            mode, db = c.get("mode"), c.get("db")
            has_db = isinstance(db, (int, float)) and not isinstance(db, bool) and 0 <= db <= 60
            if mode == "auto":
                if self.gain_mode != "auto":
                    log("HD: gain mode -> AUTO (currently %.1f dB)" % self.gain_db)
                self.gain_mode = "auto"
                self.up_hold_until = 0.0
                self.last_gain_eval = time.time()
                self.state.update(gain_mode="auto")
            elif mode == "manual" and (has_db or db is None):
                if self.gain_mode != "manual":
                    log("HD: gain mode -> MANUAL (currently %.1f dB)" % self.gain_db)
                self.gain_mode = "manual"      # db omitted = freeze at the current gain
                if has_db:
                    self._set_gain(float(db), "manual")
                self.state.update(gain_mode="manual")
        elif k == "audio_mode":
            mode = c.get("mode")
            if mode in ("auto", "digital", "analog"):
                changed = mode != self.audio_mode
                self.audio_mode = mode
                self.state.update(audio_mode=mode)
                if changed:
                    self._reset_blend()     # never carry an old offset or play point into the new mode
                    log("HD: audio mode -> %s, resyncing" % mode)
        elif k == "xdr_tune":
            khz = c["khz"]
            if 64000 <= khz <= 110000 and khz != self.state.get("freq_khz"):
                if self.enabled:
                    self.pending_tune = (khz, time.time() + 0.5)  # wait for the user to stop scrolling
                else:
                    self.state.update(freq_khz=khz, program=0)
        elif k == "shutdown":
            if self.enabled:
                self._disable()

    def _tick(self):
        now = time.time()
        if self.pending_tune and now >= self.pending_tune[1]:
            khz = self.pending_tune[0]
            self.pending_tune = None
            self._retune(khz)
        if not self.enabled:
            return
        prog = self.state.get("program")
        dec = self.decoders.get(prog)
        if (dec is None or not dec.alive()) and now - self.last_restart > 3.0:
            log("HD: decoder for HD%d not running, restarting" % (prog + 1))
            self.last_restart = now
            dec = self._spawn_decoder(prog)
        self._maybe_show_cached_logo()
        # Once the station has told us which programs it carries, start their decoders in the
        # background (one at a time) so they are already synced by the time you switch to them.
        if self.prewarm and self.state.get("synced") and now - self.last_prewarm > 1.0:
            for n in sorted(int(k) for k in list(self.state.get("programs"))):
                if (0 <= n <= MAX_PROGRAM and n not in self.decoders and n not in self.prewarmed
                        and len(self.decoders) < self.max_decoders):
                    self.prewarmed.add(n)
                    self.last_prewarm = now
                    log("HD: pre-starting decoder for HD%d" % (n + 1))
                    self._spawn_decoder(n)
                    break
        # forget decoders of other programs that died; they restart on demand
        with self.feed_lock:
            dead = [p for p, d in self.decoders.items() if p != prog and not d.alive()]
            gone = [self.decoders.pop(p) for p in dead]
        for d in gone:
            self._drop_decoder(d)
        self.state.update(audio=bool(dec) and (now - dec.last_audio) < 1.0)
        self.state.update(playing=self._playing(), acquiring=self._acquiring(now))
        if self.hd_timeout > 0 and not self.state.get("synced"):
            if self.unsynced_since is None:
                self.unsynced_since = now
            elif now - self.unsynced_since >= self.hd_timeout:
                mhz = self.state.get("freq_khz") / 1000.0
                log("HD: no HD signal on %.1f MHz after %d s, turning HD off" % (mhz, self.hd_timeout))
                self._disable(error="No HD signal found on %.1f MHz after %d seconds" % (mhz, self.hd_timeout))
                return
        else:
            self.unsynced_since = None
        if self.gain_mode == "auto":
            self._auto_gain(now)

    # ---- gain ----
    def _snap(self, db):
        gains = self.state.get("gains") or DEFAULT_GAINS
        return min(gains, key=lambda g: abs(g - db))

    def _set_gain(self, db, why=None, note=""):
        db = self._snap(db)
        old, self.gain_db = self.gain_db, db
        if why and db != old:
            log("HD: gain %.1f -> %.1f dB (%s%s)" % (old, db, why, note))
        if self.enabled:
            self.source.set_gain(db)
            self.source.take_stats()           # measure only what the new gain produces
        self.last_gain_eval = time.time()
        self.state.update(gain_db=db)

    def _auto_gain(self, now):
        """Software AGC: keep the ADC well-used but not clipping.  One tuner-gain step
        per decision; backing off is quick, raising is slow and held off after an overload
        so the loop settles instead of hunting."""
        if now - self.last_gain_eval < AUTO_PERIOD:
            return
        self.last_gain_eval = now
        stats = self.source.take_stats()
        if not stats:
            return
        peak, clip = stats
        gains = self.state.get("gains") or DEFAULT_GAINS
        cur = self._snap(self.gain_db)
        idx = gains.index(cur)
        if clip > AUTO_CLIP_FRAC or peak >= AUTO_PEAK_HI:
            idx -= 2 if clip > 10 * AUTO_CLIP_FRAC else 1
            self.up_hold_until = now + AUTO_UP_HOLD
        elif peak < AUTO_PEAK_LO and now >= self.up_hold_until:
            idx += 1
        else:
            return
        idx = max(0, min(len(gains) - 1, idx))
        if gains[idx] != cur:
            self._set_gain(gains[idx], "auto", ", peak %.2f, clip %.4f" % (peak, clip))

    # ---- transitions ----
    def _enable(self):
        self.unsynced_since = None
        self._reset_blend()
        self.state.set_starting(True)
        self.state.update(error="", enabled=True)
        self.enabled = True
        try:
            if self.link:
                self.link.send("X")          # ask rtl_xdrd to let go of the dongle
                time.sleep(0.4)
            self.source.open(self.state.get("freq_khz"), self.gain_db)
            if self.source.gains:
                self.state.update(gains=list(self.source.gains))
            self._set_gain(self.gain_db)     # snap to what the dongle really offers
            self.up_hold_until = 0.0
            self._start_decoder()
            self.state.set_starting(False)
        except FileNotFoundError:
            self._disable(error="nrsc5 not found - install it or pass --nrsc5 PATH")
        except Exception as e:  # noqa: BLE001
            self._disable(error=str(e))

    def _spawn_decoder(self, program):
        """Start an nrsc5 for `program` and register it so the feeder starts sending it IQ."""
        art = art_dir = None
        if self.art_base:
            art_dir = os.path.join(self.art_base, "p%d" % program)
            os.makedirs(art_dir, exist_ok=True)
            art = ArtManager(art_dir, self._art_publisher(program, self.epoch, self.state.get("freq_khz")))
            art.program = program
        dec = Decoder(self.args, program, self.state, self._on_pcm, self._is_active, art, art_dir)
        with self.feed_lock:
            dec.start()
            old = self.decoders.get(program)
            self.decoders[program] = dec
        if old is not None:
            self._drop_decoder(old)
        self._trim_decoders(keep=program)
        return dec

    def _drop_decoder(self, dec):
        dec.stop()
        if dec.art:
            dec.art.reset()
        with self.art_lock:
            if dec.program != self.state.get("program"):
                self.slot_art.pop(dec.program, None)

    def _trim_decoders(self, keep):
        """Enforce --max-decoders by stopping the least recently used program (never the one wanted)."""
        while True:
            with self.feed_lock:
                if len(self.decoders) <= self.max_decoders:
                    return
                victim = min((d for p, d in self.decoders.items() if p != keep), key=lambda d: d.used, default=None)
                if victim is None:
                    return
                del self.decoders[victim.program]
            log("HD: stopping idle HD%d decoder (max %d)" % (victim.program + 1, self.max_decoders))
            self._drop_decoder(victim)

    def _stop_decoders(self):
        with self.feed_lock:
            decs = list(self.decoders.values())
            self.decoders.clear()
        for d in decs:
            if d.art:
                d.art.reset()       # publishes "cleared" for whatever the active one was showing
            d.stop()
        self.prewarmed.clear()
        with self.art_lock:
            self.slot_art.clear()
            self.epoch += 1
        self._drop_cached_logo()

    def _select_program(self):
        """Make state['program'] the audible one.  Its decoder is normally already running, so this is
        instant; the first time a program is wanted its decoder is started."""
        prog = self.state.get("program")
        self.unsynced_since = None
        self._reset_blend()
        dec = self.decoders.get(prog)
        running = dec is not None and dec.alive()
        self.state.reset(track=True, station=False, programs=False)
        self.state.update(bitrate=None)
        if running:
            dec.used = time.time()
            dec.fresh = True
            if dec.meta:
                self.state.update(**dict(dec.meta))   # what this program has already told us
        self._swap_art(prog)
        if not running:
            self.last_restart = time.time()
            self._spawn_decoder(prog)

    def _start_decoder(self):
        """Fresh start on the current channel; queued IQ is stale."""
        self.last_restart = time.time()
        self._flush_iq()
        self._spawn_decoder(self.state.get("program"))

    def _restart_decoder(self):
        self.unsynced_since = None
        self._reset_blend()
        self.state.reset(track=True, station=True, programs=True)
        self.state.update(synced=False)
        self._stop_decoders()
        self._start_decoder()

    def _retune(self, khz):
        if khz != self.state.get("freq_khz"):
            self.state.update(program=0)              # a different station always starts on HD1
        self.state.update(freq_khz=khz)
        self.analog.reset_rds()
        self.analog_rds.reset()
        self.analog_buf = np.zeros(0, dtype=np.complex64)
        self.state.update(analog_ps="", analog_rt="", analog_pi="", analog_stereo=False)
        if self.enabled:
            self.source.set_freq(khz)
            self._restart_decoder()

    def _flush_iq(self):
        while True:
            try:
                self.iq_q.get_nowait()
            except queue.Empty:
                break

    def _disable(self, error=""):
        was = self.enabled
        self.enabled = False
        self.pending_tune = None
        self._stop_decoders()
        self.source.close()
        self._flush_iq()
        while True:
            try:
                self.analog_iq_q.get_nowait()
            except queue.Empty:
                break
        self.analog_buf = np.zeros(0, dtype=np.complex64)
        self.state.set_starting(False)
        self.state.update(enabled=False, audio=False, playing="", acquiring=False, error=error)
        self.state.reset()
        if was and self.link:
            # X0 clears park mode in rtl_xdrd; then x starts analog FM again.
            # Plain "x" is ignored while parked so the webserver cannot steal
            # the dongle back from HD.
            self.link.send("X0")
            time.sleep(0.05)
            self.link.send("x")
        log("HD: off" + (" (%s)" % error if error else ""))


# ----------------------------------------------------------------------------
# Local JSON control port for the webserver plugin
# ----------------------------------------------------------------------------
class ControlServer:
    def __init__(self, host, port, rx):
        self.host, self.port, self.rx = host, port, rx
        self.clients = {}
        self.clock = threading.Lock()
        rx.art_cb = self.push

    def push(self, obj):
        with self.clock:
            targets = list(self.clients.items())
        for c, lk in targets:
            if not self._send(c, lk, obj):
                with self.clock:
                    self.clients.pop(c, None)

    def serve(self):
        threading.Thread(target=self._broadcaster, daemon=True).start()
        srv = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
        srv.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
        srv.bind((self.host, self.port))
        srv.listen(5)
        log("HD control port listening on %s:%d" % (self.host, self.port))
        while True:
            c, addr = srv.accept()
            with self.clock:
                if len(self.clients) >= MAX_CONTROL_CLIENTS:
                    c.close()
                    continue
                lk = threading.Lock()
                self.clients[c] = lk
            threading.Thread(target=self._client, args=(c, lk), daemon=True).start()

    def _send(self, c, lk, obj):
        data = (json.dumps(obj, separators=(",", ":")) + "\n").encode()
        try:
            with lk:
                c.sendall(data)
            return True
        except OSError:
            return False

    def _client(self, c, lk):
        c.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
        self._send(c, lk, {"type": "status", "state": self.rx.state.snapshot()})
        for art_msg in self.rx.art_msgs.values():
            self._send(c, lk, art_msg)
        try:
            f = c.makefile("rb")
            for raw in iter(lambda: f.readline(MAX_CONTROL_LINE + 1), b""):
                if len(raw) > MAX_CONTROL_LINE or not raw.endswith(b"\n"):
                    log("HD: closing control client with oversized or unterminated line")
                    break
                try:
                    msg = json.loads(raw.decode("utf-8", errors="ignore"))
                except ValueError:
                    continue
                if isinstance(msg, dict) and msg.get("cmd") not in (None, "status"):
                    self.rx.command(msg)
                self._send(c, lk, {"type": "status", "state": self.rx.state.snapshot()})
        except OSError:
            pass
        finally:
            with self.clock:
                self.clients.pop(c, None)
            try:
                c.close()
            except OSError:
                pass

    def _broadcaster(self):
        ev = self.rx.state.changed
        while True:
            ev.wait()
            time.sleep(0.1)          # coalesce bursts (metadata arrives in several lines)
            ev.clear()
            obj = {"type": "status", "state": self.rx.state.snapshot()}
            with self.clock:
                targets = list(self.clients.items())
            for c, lk in targets:
                if not self._send(c, lk, obj):
                    with self.clock:
                        self.clients.pop(c, None)


# ----------------------------------------------------------------------------
def main():
    ap = argparse.ArgumentParser(description="HD Radio (NRSC-5) server for FM-DX Webserver + rtl_xdrd")
    ap.add_argument("--host", default="127.0.0.1", help="control-port bind address (plugin connects here)")
    ap.add_argument("--port", type=int, default=7374, help="control port")
    ap.add_argument("--xdr-host", default="127.0.0.1", help="rtl_xdrd address")
    ap.add_argument("--xdr-port", type=int, default=7373)
    ap.add_argument("--xdr-password", default="", help="rtl_xdrd password")
    ap.add_argument("--no-xdr-link", action="store_true",
                    help="don't talk to rtl_xdrd (HD server owns the dongle, no analog hand-off)")
    ap.add_argument("--nrsc5", default="nrsc5", help="path to the nrsc5 executable")
    ap.add_argument("--nrsc5-args", default="", help="extra arguments passed to nrsc5")
    ap.add_argument("--device-index", type=int, default=0)
    ap.add_argument("--gain", default="auto",
                    help="'auto' (software auto-gain, adjustable from the web panel) or a fixed tuner gain in dB; "
                         "this is only the starting mode - listeners can change it live")
    ap.add_argument("--ppm", type=int, default=0)
    ap.add_argument("--freq", type=float, default=87.9, help="initial frequency in MHz")
    ap.add_argument("--program", type=int, default=0, choices=range(MAX_PROGRAM + 1),
                    help="initial program (0 = HD1)")
    ap.add_argument("--audio-device", default=None, help="same device rtl_xdrd uses")
    ap.add_argument("--no-audio", action="store_true")
    ap.add_argument("--iq-file", default=None, help="replay a CU8 IQ file instead of using the RTL-SDR")
    ap.add_argument("--max-decoders", type=int, default=MAX_PROGRAM + 1, choices=range(1, MAX_PROGRAM + 2),
                    help="how many programs' nrsc5 processes may run at once (each visited program stays "
                         "running so switching back is instant); lower it on a slow CPU - the least recently used is stopped")
    ap.add_argument("--no-prewarm", action="store_true",
                    help="don't start the other programs' decoders in the background; each starts (and syncs) "
                         "only when you first select it, which saves CPU but makes that first switch slow")
    ap.add_argument("--hd-timeout", type=float, default=30.0,
                    help="turn HD off and return to analog if no HD signal is found within this many seconds (0 = never)")
    ap.add_argument("--autostart", action="store_true", help="enter HD mode immediately")
    ap.add_argument("--logo-dir", default=None,
                    help="folder where HD1 station logos are cached while the server runs (deleted on exit); "
                         "default: 'station_logos' next to this script")
    ap.add_argument("--no-art", action="store_true", help="don't fetch/send album art")
    ap.add_argument("--debug", action="store_true")
    ap.add_argument("--debug-nrsc5", action="store_true", help="echo every nrsc5 log line")
    ap.add_argument("--list-audio", action="store_true")
    args = ap.parse_args()
    # The plugin control protocol has no authentication. Keep it on loopback so
    # a caller cannot start/stop the tuner or change gain from another host.
    if args.host != "localhost":
        try:
            loopback = ipaddress.ip_address(args.host).is_loopback
        except ValueError:
            loopback = False
        if not loopback:
            ap.error("the unauthenticated control port must bind to localhost/loopback")
    if args.list_audio:
        list_audio()
        return
    if args.audio_device is not None and args.audio_device.isdigit():
        args.audio_device = int(args.audio_device)
    rx = HdReceiver(args)

    def _terminate(signum, frame):
        raise KeyboardInterrupt        # same clean shutdown path as Ctrl+C
    for name in ("SIGTERM", "SIGBREAK"):
        if hasattr(signal, name):
            try:
                signal.signal(getattr(signal, name), _terminate)
            except (ValueError, OSError):
                pass
    if args.autostart:
        rx.command({"cmd": "enable"})
    try:
        ControlServer(args.host, args.port, rx).serve()
    except KeyboardInterrupt:
        pass
    finally:
        rx.command({"cmd": "shutdown"})
        time.sleep(1.0)  # let the worker hand the dongle back to rtl_xdrd
        rx.cleanup_logos()


if __name__ == "__main__":
    main()
