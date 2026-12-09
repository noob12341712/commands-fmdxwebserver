/*
 * HD Radio plugin - browser half.
 * Adds an "HD" button to the plugin panel and a small floating window to switch
 * HD mode on/off, pick HD1-HD4 and view station / track / signal information.
 * Talks to hd_server.py only through the webserver's /data_plugins websocket
 * and hdradio_server.js.
 */
(() => {
    'use strict';

    const BTN_ID = 'hdradio-button';
    const WS_URL = (location.protocol === 'https:' ? 'wss://' : 'ws://') + location.host + '/data_plugins';
    const BROADCAST = '255.255.255.255';

    let ws = null;
    let online = false;     // hd_server.py reachable (as reported by the server half)
    let readOnly = false;
    let gainReadOnly = false;
    let gainHoldUntil = 0;  // ignore server gain echoes briefly after the user moves the slider
    let gainTimer = null;
    let arts = { logo: null, track: null, traffic: null, radar: null }; // separate AAS image purposes
    let st = null;          // last state from hd_server.py
    let analog = { online: false, mode: 'auto', db: null, last: null, gains: [] };   // analog (HD off) tuner gain, from rtl_xdrd.py
    let ident = { pi: '', tx: null };   // PI code + transmitter-database match, resolved by hdradio_server.js
    let hdMark = '';            // data URL of the HD logo, sent by hdradio_server.js
    let panel = null;
    let btn = null;
    let artPop = null;          // album art shown inside the PS box on the main tuner screen
    let lastErr = '';
    let toastTimer = null;
    // Remove data written by the earlier optional preset/song-history UI.
    try { localStorage.removeItem('hdradio.presets.v1'); localStorage.removeItem('hdradio.songlog.v1'); } catch (_) { /* storage may be disabled */ }

    // ------------------------------------------------------------ websocket
    const ART_KINDS = ['logo', 'track', 'traffic', 'radar'];
    const ART_ID = /^[A-Za-z0-9_-]{1,32}$/;
    const BASE64 = /^(?:[A-Za-z0-9+/]{4})*(?:[A-Za-z0-9+/]{2}==|[A-Za-z0-9+/]{3}=)?$/;

    function textField(value, max = 512) {
        return typeof value === 'string' ? value.slice(0, max) : '';
    }

    function finiteField(value) {
        return typeof value === 'number' && Number.isFinite(value) ? value : null;
    }

    // Websocket broadcasts share a channel with other clients. Normalize the
    // server payload before render() uses number methods or indexes its fields.
    function normalizeState(value) {
        if (!value || typeof value !== 'object' || Array.isArray(value)) return null;
        const state = Object.create(null);
        state.enabled = value.enabled === true;
        state.status = ['off', 'starting', 'searching', 'locked', 'error'].includes(value.status) ? value.status : 'off';
        state.error = textField(value.error);
        state.freq_khz = Number.isInteger(value.freq_khz) && value.freq_khz >= 64000 && value.freq_khz <= 110000 ? value.freq_khz : 64000;
        state.program = Number.isInteger(value.program) && value.program >= 0 && value.program <= 3 ? value.program : 0;
        state.synced = value.synced === true;
        state.acquiring = value.acquiring === true;
        state.audio = value.audio === true;
        state.playing = ['hd', 'analog'].includes(value.playing) ? value.playing : '';
        state.audio_mode = ['auto', 'digital', 'analog'].includes(value.audio_mode) ? value.audio_mode : 'auto';
        state.analog_ps = textField(value.analog_ps, 64);
        state.analog_rt = textField(value.analog_rt, 256);
        state.analog_stereo = value.analog_stereo === true;
        state.analog_pi = /^[0-9A-Fa-f]{4}$/.test(value.analog_pi || '') ? value.analog_pi.toUpperCase() : '';
        for (const key of ['station', 'slogan', 'message', 'country', 'title', 'artist', 'album', 'genre']) {
            state[key] = textField(value[key]);
        }
        for (const key of ['fcc_id', 'bitrate', 'mer', 'mer_lo', 'mer_hi', 'gain_db']) {
            state[key] = finiteField(value[key]);
        }
        state.gain_mode = value.gain_mode === 'manual' ? 'manual' : 'auto';
        state.gain_supported = value.gain_supported !== false;
        state.gains = Array.isArray(value.gains) ? value.gains.slice(0, 128).filter((n) => typeof n === 'number' && Number.isFinite(n) && n >= 0 && n <= 60) : [];
        state.programs = Object.create(null);
        if (value.programs && typeof value.programs === 'object' && !Array.isArray(value.programs)) {
            for (let n = 0; n < 4; n++) {
                const name = value.programs[String(n)];
                if (typeof name === 'string') state.programs[String(n)] = name.slice(0, 128);
            }
        }
        state.art_ids = Object.create(null);
        if (value.art_ids && typeof value.art_ids === 'object' && !Array.isArray(value.art_ids)) {
            for (const kind of ART_KINDS) {
                if (typeof value.art_ids[kind] === 'string' && ART_ID.test(value.art_ids[kind])) {
                    state.art_ids[kind] = value.art_ids[kind];
                }
            }
        }
        return state;
    }

    function normalizeAnalog(value) {
        if (!value || typeof value !== 'object' || Array.isArray(value)) return { online: false, mode: 'auto', db: null, last: null, gains: [] };
        return {
            online: value.online === true,
            mode: value.mode === 'manual' ? 'manual' : 'auto',
            db: finiteField(value.db),
            last: finiteField(value.last),
            gains: Array.isArray(value.gains) ? value.gains.slice(0, 64).filter((n) => typeof n === 'number' && Number.isFinite(n) && n >= 0 && n <= 60) : [],
        };
    }

    function normalizeIdent(value) {
        const out = { pi: '', tx: null };
        if (!value || typeof value !== 'object' || Array.isArray(value)) return out;
        if (typeof value.pi === 'string' && /^[0-9A-Fa-f]{4}$/.test(value.pi)) out.pi = value.pi.toUpperCase();
        const t = value.tx;
        if (t && typeof t === 'object' && !Array.isArray(t)) {
            out.tx = {
                station: textField(t.station, 64), city: textField(t.city, 64), itu: textField(t.itu, 64),
                erp: textField(t.erp, 16), pol: textField(t.pol, 8),
                distance: finiteField(t.distance), azimuth: finiteField(t.azimuth),
            };
        }
        return out;
    }

    function connect() {
        ws = new WebSocket(WS_URL);
        ws.addEventListener('open', () => send({ kind: 'hello' }));
        ws.addEventListener('message', (ev) => {
            if (typeof ev.data !== 'string' || ev.data.length > 600000) return;
            let m;
            try { m = JSON.parse(ev.data); } catch (e) { return; }
            if (!m || m.type !== 'hdradio' || !m.value || m.value.from !== 'server') return;
            if (m.value.kind === 'mark') {
                const b64 = m.value.b64;
                hdMark = typeof b64 === 'string' && b64 && b64.length <= 500000 && b64.length % 4 === 0 && BASE64.test(b64)
                    ? 'data:image/png;base64,' + b64 : '';
                render();
                return;
            }
            if (m.value.kind === 'art') {
                const kind = m.value.asset_kind;
                if (ART_KINDS.includes(kind)) {
                    if (m.value.id === '') {
                        arts[kind] = null;
                    } else if (typeof m.value.id === 'string' && ART_ID.test(m.value.id) &&
                               (m.value.mime === 'image/jpeg' || m.value.mime === 'image/png') &&
                               typeof m.value.b64 === 'string' && m.value.b64.length <= 500000 &&
                               m.value.b64.length > 0 &&
                               m.value.b64.length % 4 === 0 && BASE64.test(m.value.b64)) {
                        arts[kind] = { id: m.value.id, src: 'data:' + m.value.mime + ';base64,' + m.value.b64 };
                    } else {
                        return;
                    }
                    render();
                }
                return;
            }
            if (m.value.kind === 'status') {
                online = m.value.online === true;
                readOnly = m.value.readOnly === true;
                gainReadOnly = m.value.gainReadOnly === true;
                st = normalizeState(m.value.state) || st;
                analog = normalizeAnalog(m.value.analog);
                ident = normalizeIdent(m.value.ident);
                render();
            }
        });
        ws.addEventListener('close', () => { online = false; render(); setTimeout(connect, 3000); });
        ws.addEventListener('error', () => { try { ws.close(); } catch (e) { /* ignore */ } });
    }

    function send(value) {
        if (!ws || ws.readyState !== WebSocket.OPEN) return;
        ws.send(JSON.stringify({
            type: 'hdradio',
            value: Object.assign({ from: 'client' }, value),
            source: 'client',
            target: BROADCAST,
        }));
    }

    // Analog FM only carries the main program, so the automatic fallback applies to HD1 only.
    function analogFallback(s) {
        return s.audio_mode === 'analog' || (s.audio_mode === 'auto' && s.program === 0);
    }

    function command(cmd, extra) {
        send(Object.assign({ kind: 'command', cmd: cmd }, extra || {}));
    }

    // Frequency currently shown by the webserver (MHz text -> kHz), if we can find it.
    function displayedKhz() {
        const el = document.getElementById('data-frequency');
        const mhz = el ? parseFloat(el.textContent) : NaN;
        const khz = Math.round(mhz * 1000);
        return khz >= 64000 && khz <= 110000 ? khz : undefined;
    }

    // ------------------------------------------------------------ UI
    const CSS = `
    #hdradio-panel{position:fixed;z-index:10000;right:16px;bottom:70px;width:320px;height:min(58vh,480px);
      min-width:260px;min-height:220px;max-width:calc(100vw - 32px);max-height:calc(100vh - 90px);
      resize:both;overflow:auto;display:none;
      background:var(--color-main,#1c1d26);color:var(--color-text,#e8e8ee);border:1px solid var(--color-3,#444);
      border-radius:10px;box-shadow:0 6px 24px rgba(0,0,0,.45);font-size:14px;user-select:none}
    #hdradio-panel .hd-head{display:flex;align-items:center;gap:8px;padding:8px 10px;cursor:move;
      border-bottom:1px solid var(--color-3,#444)}
    #hdradio-panel .hd-title{font-weight:700;flex:1}
    #hdradio-panel .hd-pill{font-size:11px;padding:2px 8px;border-radius:99px;background:#555;color:#fff}
    #hdradio-panel .hd-pill.locked{background:#1f9d55}#hdradio-panel .hd-pill.searching,
    #hdradio-panel .hd-pill.starting{background:#c27c0e}#hdradio-panel .hd-pill.error{background:#c0392b}
    #hdradio-panel .hd-x{background:none;border:0;color:inherit;font-size:18px;cursor:pointer;line-height:1}
    #hdradio-panel .hd-body{padding:10px;display:flex;flex-direction:column;gap:8px}
    #hdradio-panel button.hd-main,#hdradio-panel .hd-progs button,#hdradio-panel button.hd-auto{border:1px solid var(--color-3,#555);
      background:var(--color-2,#2a2b36);color:inherit;border-radius:6px;padding:7px 0;cursor:pointer;font:inherit}
    #hdradio-panel button.hd-main.on,#hdradio-panel button.hd-auto.on{background:#1f9d55;border-color:#1f9d55;color:#fff}
    .hdradio-gain{display:flex;align-items:center;gap:6px;font-size:12px;color:var(--color-text,#e8e8ee)}
    .hdradio-gain button{flex:0 0 auto;width:auto!important;height:auto!important;min-height:0!important;margin:0!important;
      border:1px solid var(--color-3,#555);background:var(--color-2,#2a2b36);color:inherit;
      border-radius:6px;padding:3px 9px;font:inherit;font-size:11px;cursor:pointer}
    .hdradio-gain button.on{background:#1f9d55;border-color:#1f9d55;color:#fff}
    .hdradio-gain button:disabled,.hdradio-gain input:disabled{opacity:.4;cursor:not-allowed}
    .hdradio-gain input[type=range]{flex:1 1 auto;min-width:60px;width:auto!important;height:18px!important;margin:0;padding:0;
      -webkit-appearance:auto;appearance:auto;background:none!important;border:0!important;border-radius:0!important;cursor:pointer}
    .hdradio-gain .hd-gval{min-width:52px;text-align:right}
    #hdradio-panel .hd-progs{display:grid;grid-template-columns:repeat(4,1fr);gap:6px}
    #hdradio-panel select.hd-audio-mode{width:100%;border:1px solid var(--color-3,#555);background:var(--color-2,#2a2b36);color:inherit;border-radius:6px;padding:6px;font:inherit}
    #hdradio-panel .hd-progs button.active{background:var(--color-4,#3b6fd4);border-color:var(--color-4,#3b6fd4);color:#fff}
    #hdradio-panel button:disabled{opacity:.4;cursor:not-allowed}
    #hdradio-panel .hd-image-group{display:none;gap:5px;align-items:center;flex-direction:column}
    #hdradio-panel .hd-image-label{font-size:11px;opacity:.7;text-transform:uppercase;letter-spacing:.05em}
    #hdradio-panel img.hd-art{display:block;align-self:center;width:150px!important;height:150px!important;max-width:100%;
      object-fit:contain;border-radius:8px;box-shadow:0 2px 10px rgba(0,0,0,.4)}
    #hdradio-panel img.hd-art.map{width:100%!important;height:auto!important;max-height:190px;object-fit:contain;cursor:zoom-in;background:#2b2d3a}
    #hdradio-lightbox{position:fixed;inset:0;z-index:100000;display:none;flex-direction:column;align-items:center;justify-content:center;
      gap:8px;background:rgba(0,0,0,.85);cursor:zoom-out;padding:16px;box-sizing:border-box}
    #hdradio-lightbox img{max-width:96vw;max-height:88vh;object-fit:contain;background:#2b2d3a;border-radius:6px}
    #hdradio-lightbox div{color:#fff;font-size:13px;opacity:.85}
    #hdradio-panel .hd-station{font-weight:700;font-size:16px;min-height:1.2em}
    #hdradio-panel .hd-sub{opacity:.75;font-size:12px;min-height:1em;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}
    #hdradio-panel .hd-track{font-size:14px;min-height:1.2em;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}
    #hdradio-panel .hd-meter{display:flex;align-items:center;gap:6px;font-size:11px;opacity:.9}
    #hdradio-panel .hd-bar{flex:1;height:6px;background:rgba(127,127,127,.3);border-radius:3px;overflow:hidden}
    #hdradio-panel .hd-bar i{display:block;height:100%;width:0;background:#1f9d55}
    #hdradio-panel .hd-err{color:#ff6b5e;font-size:12px}
    /* top-bar button: the HD logo replaces the antenna icon; same colour as the other top-bar icons */
    #${BTN_ID}.has-mark i{display:inline-block;width:16px;height:16px;vertical-align:middle;background-color:currentColor;
      -webkit-mask:var(--hd-mark) center/contain no-repeat;mask:var(--hd-mark) center/contain no-repeat}
    #${BTN_ID}.has-mark i::before{content:none!important}
    #hdradio-fallback-btn{position:fixed;z-index:9999;right:16px;bottom:16px;padding:8px 14px;border-radius:99px;
      border:1px solid var(--color-3,#555);background:var(--color-main,#1c1d26);color:var(--color-text,#eee);cursor:pointer}
    #hdradio-main-badge{box-shadow:0 0 0 1px rgba(0,0,0,.25)}
    #hdradio-main-progs{display:none;grid-template-columns:repeat(2,auto);gap:3px;margin-left:10px;vertical-align:middle;line-height:1}
    #hdradio-main-progs button{margin:0;padding:3px 7px;min-width:34px;border-radius:4px;border:1px solid rgba(255,255,255,.28);
      background:rgba(31,157,85,.18);color:inherit;font:inherit;font-size:11px;font-weight:800;letter-spacing:.5px;line-height:1.2;
      cursor:pointer;box-shadow:none}
    #hdradio-main-progs button:hover:not(:disabled):not(.active){background:rgba(31,157,85,.4)}
    #hdradio-main-progs button.active{background:#1f9d55;border-color:#1f9d55;color:#fff;cursor:default}
    #hdradio-main-progs button.active.unlocked{background:#c27c0e;border-color:#c27c0e}
    #hdradio-main-progs button:disabled:not(.active){opacity:.3;cursor:not-allowed}
    #hdradio-art-pop{display:none;opacity:0;transition:opacity .35s ease;pointer-events:none;z-index:2}
    #hdradio-art-pop.show{opacity:1}
    #hdradio-art-pop img{display:block;object-fit:contain;width:100%!important;height:100%!important;max-width:none}
    /* docked: its own tile in the PS / PTY row, styled like its neighbours (panel classes are copied from the PS tile) */
    #hdradio-art-pop.hd-art-tile{position:relative;box-sizing:border-box;flex-direction:row;align-items:center;justify-content:center;
      align-self:stretch;padding:0;overflow:hidden;margin-left:18px!important}
    #hdradio-art-pop.hd-art-tile img{position:absolute;left:22px;top:18px;width:calc(100% - 44px)!important;height:calc(100% - 36px)!important;
      border-radius:8px;box-shadow:none}
    #hdradio-art-pop.empty img{display:none}
    #hdradio-art-pop.hd-art-tile.empty::after{content:'HD';font-weight:700;font-size:26px;letter-spacing:2px;opacity:.18}
    /* HD light, like a car radio: grey on analog, yellow while the HD audio is playing */
    #hdradio-art-pop.hd-art-tile.empty::after{transition:color .5s,opacity .5s,text-shadow .5s}
    #hdradio-art-pop.hd-art-tile.empty.playing-hd::after{color:#ffcc00;opacity:1;text-shadow:0 0 10px rgba(255,204,0,.45)}
    #hdradio-art-pop.hd-art-tile:not(.empty)::after{content:'HD';position:absolute;right:6px;bottom:3px;font-weight:800;
      font-size:12px;letter-spacing:1px;opacity:.3;transition:color .5s,opacity .5s}
    #hdradio-art-pop.hd-art-tile:not(.empty).playing-hd::after{color:#ffcc00;opacity:1}
    /* with a logo file: the logo is used as a mask, so it takes the light's grey / yellow colour */
    #hdradio-art-pop.hd-art-tile.has-mark::after{content:''!important;position:absolute;text-shadow:none!important;
      background-color:currentColor;-webkit-mask:var(--hd-mark) center/contain no-repeat;mask:var(--hd-mark) center/contain no-repeat;
      transition:background-color .5s,opacity .5s}
    #hdradio-art-pop.hd-art-tile.has-mark.empty::after{left:18%;right:18%;top:20%;bottom:20%;opacity:.25}
    #hdradio-art-pop.hd-art-tile.has-mark:not(.empty)::after{right:5px;bottom:4px;width:20px;height:20px;opacity:.35}
    #hdradio-art-pop.hd-art-tile.has-mark.playing-hd::after{background-color:#ef972c;opacity:1}
    /* syncing: fade smoothly between grey and orange, until the HD audio fades in */
    #hdradio-art-pop.hd-art-tile.has-mark.acquiring::after{animation:hdradio-flash 1.4s ease-in-out infinite}
    @keyframes hdradio-flash{50%{background-color:#ef972c;opacity:1}}
    /* spin every time the picture changes */
    @keyframes hdradio-spin{0%{transform:rotate(-360deg) scale(.2);opacity:0}60%{opacity:1}100%{transform:rotate(0) scale(1);opacity:1}}
    #hdradio-art-pop img.hd-spin{animation:hdradio-spin .8s cubic-bezier(.2,.7,.2,1) 1}
    @media (prefers-reduced-motion:reduce){#hdradio-art-pop img.hd-spin{animation:none}}
    /* fallback when no PS box is found: float bottom-left */
    #hdradio-art-pop.floating{position:fixed;left:16px;bottom:16px;width:150px;height:150px;z-index:9998}
    #hdradio-art-pop.floating img{border-radius:8px;box-shadow:0 2px 10px rgba(0,0,0,.45)}
    #hdradio-main-btn{display:block;box-sizing:border-box;width:100%;max-width:100%;height:48px;border:0;border-radius:15px;
      cursor:pointer;font-weight:700;font-size:15px;letter-spacing:.3px;padding:0 12px;
      color:var(--color-main,#10201a);background:var(--color-4,#4fb28a);transition:filter .15s,background .15s}
    #hdradio-main-btn:hover{filter:brightness(1.1)}
    #hdradio-main-btn.on{background:#1f9d55;color:#fff}
    #hdradio-main-btn.searching{background:#c27c0e;color:#fff}
    #hdradio-main-btn:disabled{opacity:.5;cursor:not-allowed;filter:none}
    #hdradio-toast{position:fixed;z-index:10001;left:50%;top:16px;transform:translateX(-50%);display:none;max-width:90vw;
      padding:9px 16px;border-radius:8px;background:#c0392b;color:#fff;font-size:14px;box-shadow:0 4px 16px rgba(0,0,0,.4)}
    #hdradio-data-rt0{font-weight:600}
    #hdradio-data-rt1{opacity:.9;font-size:12px}
    `;

    function el(tag, cls, text) {
        const e = document.createElement(tag);
        if (cls) e.className = cls;
        if (text !== undefined) e.textContent = text;
        return e;
    }

    const ui = {};

    // ------------------------------------------------------------ gain control (used in the panel AND on the main page)
    // Which gain does the control drive right now? With HD on the dongle belongs to the HD decoder,
    // so the slider is the HD gain. With HD off it is the analog tuner gain in rtl_xdrd.py.
    function gainSource() {
        if (st && st.enabled) {
            return { kind: 'hd', cmd: 'gain', label: 'HD gain', mode: st.gain_mode, db: st.gain_db, gains: st.gains || [],
                     ok: st.gain_supported !== false && (st.gains || []).length > 0 };
        }
        return { kind: 'analog', cmd: 'analog_gain', label: 'Analog gain', mode: analog.mode, db: analog.db, last: analog.last, gains: analog.gains,
                 ok: analog.online && analog.gains.length > 0 };
    }

    function buildGainControl() {
        const g = { row: el('div', 'hdradio-gain') };
        g.label = el('span', '', 'HD gain');
        g.auto = el('button', '', 'Auto');
        g.auto.title = 'Automatic gain: keeps the SDR from overloading or being starved';
        g.auto.addEventListener('click', () => {
            const src = gainSource();
            command(src.cmd, src.mode === 'auto' ? { mode: 'manual' } : { mode: 'auto' });
        });
        g.slider = document.createElement('input');
        g.slider.type = 'range';
        g.slider.min = '0'; g.slider.max = '0'; g.slider.step = '1';
        g.val = el('span', 'hd-gval', '');
        g.slider.addEventListener('input', () => {
            const src = gainSource();
            const db = src.gains[Number(g.slider.value)];
            if (db === undefined) return;
            g.val.textContent = db.toFixed(1) + ' dB';
            gainHoldUntil = Date.now() + 1200;
            clearTimeout(gainTimer);
            gainTimer = setTimeout(() => command(src.cmd, { mode: 'manual', db: db }), 250);  // send once the slider rests
        });
        g.row.append(g.label, g.auto, g.slider, g.val);
        return g;
    }

    function renderGain(g, show) {
        const src = gainSource();
        const gains = src.gains;
        const ok = !!show && src.ok;
        g.row.style.display = ok ? '' : 'none';
        if (!ok) return;
        g.label.textContent = src.label;
        g.slider.title = src.label.replace('gain', 'RF gain') + ' (moving this switches to manual gain)';
        const canGain = !readOnly && !gainReadOnly && (src.kind === 'analog' ? analog.online : online);
        g.auto.classList.toggle('on', src.mode === 'auto');
        g.auto.disabled = !canGain;
        g.slider.disabled = !canGain;
        if (Date.now() < gainHoldUntil) return;   // user is mid-drag: don't fight them
        // Analog auto mode can't report the level the tuner chose: show "Auto" and park the slider
        // on the last manual level, which is where the Auto button takes you back to.
        const autoAnalog = src.kind === 'analog' && src.mode === 'auto';
        const shown = autoAnalog ? null : src.db;
        const at = shown != null ? shown : (autoAnalog ? src.last : null);
        let idx = 0;
        if (at != null) {
            let best = Infinity;
            gains.forEach((v, i) => { const d = Math.abs(v - at); if (d < best) { best = d; idx = i; } });
        }
        g.slider.max = String(gains.length - 1);
        g.slider.value = String(idx);
        g.val.textContent = shown != null ? shown.toFixed(1) + ' dB' : (autoAnalog ? 'Auto' : '');
    }


    function buildPanel() {
        const style = document.createElement('style');
        style.textContent = CSS;
        document.head.appendChild(style);

        panel = el('div');
        panel.id = 'hdradio-panel';

        const head = el('div', 'hd-head');
        head.appendChild(el('span', 'hd-title', 'HD Radio'));
        ui.pill = el('span', 'hd-pill', 'offline');
        const close = el('button', 'hd-x', '\u00d7');
        close.setAttribute('aria-label', 'Close');
        close.addEventListener('click', () => { panel.style.display = 'none'; });
        head.append(ui.pill, close);

        const body = el('div', 'hd-body');
        ui.toggle = el('button', 'hd-main', 'Turn HD on');
        ui.toggle.addEventListener('click', () => {
            if (st && st.enabled) command('disable');
            else command('enable', { khz: displayedKhz(), program: st ? st.program : 0 });
        });
        ui.audioMode = el('select', 'hd-audio-mode');
        [['auto', 'Automatic fallback (HD1 only)'], ['digital', 'Digital only'], ['analog', 'Analog FM only']].forEach(([value, label]) => {
            const option = document.createElement('option'); option.value = value; option.textContent = label; ui.audioMode.appendChild(option);
        });
        ui.audioMode.addEventListener('change', () => command('audio_mode', { mode: ui.audioMode.value }));

        const progs = el('div', 'hd-progs');
        ui.progs = [];
        for (let n = 0; n < 4; n++) {
            const b = el('button', '', 'HD' + (n + 1));
            b.addEventListener('click', () => command('program', { n: n }));
            progs.appendChild(b);
            ui.progs.push(b);
        }

        ui.logoGroup = el('div', 'hd-image-group');
        ui.logoLabel = el('div', 'hd-image-label', 'Station logo');
        ui.logo = document.createElement('img'); ui.logo.className = 'hd-art'; ui.logo.alt = 'Station logo';
        ui.logoGroup.append(ui.logoLabel, ui.logo);
        ui.trackGroup = el('div', 'hd-image-group');
        ui.trackLabel = el('div', 'hd-image-label', 'Now playing');
        ui.track = document.createElement('img'); ui.track.className = 'hd-art'; ui.track.alt = 'Song album artwork';
        ui.trackGroup.append(ui.trackLabel, ui.track);
        ui.trafficGroup = el('div', 'hd-image-group');
        ui.trafficLabel = el('div', 'hd-image-label', 'Traffic map');
        ui.traffic = document.createElement('img'); ui.traffic.className = 'hd-art map'; ui.traffic.alt = 'HD Radio traffic map';
        ui.trafficGroup.append(ui.trafficLabel, ui.traffic);
        ui.radarGroup = el('div', 'hd-image-group');
        ui.radarLabel = el('div', 'hd-image-label', 'Weather radar');
        ui.radar = document.createElement('img'); ui.radar.className = 'hd-art map'; ui.radar.alt = 'HD Radio weather radar';
        ui.radarGroup.append(ui.radarLabel, ui.radar);
        [[ui.traffic, 'traffic', 'Traffic map'], [ui.radar, 'radar', 'Weather radar']].forEach(([img, kind, label]) => {
            img.title = 'Click to enlarge';
            img.addEventListener('click', () => { if (img.getAttribute('src')) openLightbox(kind, label); });
        });
        ui.station = el('div', 'hd-station');
        ui.slogan = el('div', 'hd-sub');
        ui.title = el('div', 'hd-track');
        ui.artist = el('div', 'hd-sub');
        const meter = el('div', 'hd-meter');
        const bar = el('div', 'hd-bar');
        ui.merBar = document.createElement('i');
        bar.appendChild(ui.merBar);
        ui.merVal = el('span', '', '');
        meter.append(el('span', '', 'MER'), bar, ui.merVal);
        ui.gain = buildGainControl();
        const gainRow = ui.gain.row;
        ui.info = el('div', 'hd-sub');
        ui.msg = el('div', 'hd-sub');
        ui.err = el('div', 'hd-err');

        body.append(ui.toggle, ui.audioMode, progs, ui.station, ui.slogan, ui.logoGroup, ui.trackGroup, ui.trafficGroup, ui.radarGroup, ui.title, ui.artist, meter, gainRow, ui.info, ui.msg, ui.err);
        panel.append(head, body);
        document.body.appendChild(panel);
        makeDraggable(panel, head);
        buildArtPopup();
        render();
    }

    // ------------------------------------------------------------ album art inside the main-screen PS box
    function findArtHost() {
        const ps = document.getElementById('data-ps');
        if (!ps) return null;
        return ps.closest('.panel-75, .panel-100, .panel-50, .panel-33') || ps.parentElement;
    }

    const ART_GAP = 18;         // px between the PS tile and the art tile
    let artHost = null;         // PS tile the art tile is docked next to

    function releaseArtLayout() {
        if (!artHost) return;
        artHost.style.width = artHost.dataset.hdradioW || '';
        artHost.style.boxSizing = artHost.dataset.hdradioBox || '';
        delete artHost.dataset.hdradioW;
        delete artHost.dataset.hdradioBox;
        artHost = null;
    }

    // Split the PS tile's width: ~60% stays PS, ~40% becomes the logo tile (total row width unchanged).
    function applyArtLayout(host) {
        const parent = host.parentElement;
        if (!parent || !parent.clientWidth) return;
        if (artHost !== host) {
            releaseArtLayout();
            artHost = host;
            host.dataset.hdradioW = host.style.width || '';
            host.dataset.hdradioBox = host.style.boxSizing || '';
            host.dataset.hdradioPct = String((host.offsetWidth / parent.clientWidth) * 100);
        }
        const pct = parseFloat(host.dataset.hdradioPct) || 40;
        artPop.style.setProperty('margin-left', ART_GAP + 'px', 'important');   // theme may zero panel margins
        const cs = getComputedStyle(artPop);
        const m = (parseFloat(cs.marginLeft) || 0) + (parseFloat(cs.marginRight) || 0);
        host.style.boxSizing = 'border-box';
        host.style.width = (pct * 0.6).toFixed(3) + '%';
        artPop.style.width = 'calc(' + (pct * 0.4).toFixed(3) + '% - ' + m + 'px)';
        artPop.style.minHeight = host.offsetHeight + 'px';
    }

    function placeArtPopup() {
        const host = findArtHost();
        if (host && host.parentElement) {
            if (artPop.previousElementSibling !== host) host.after(artPop);
            if (artPop.dataset.docked !== '1') {
                // borrow the PS tile's panel classes so the tile matches the theme (background, radius, margins)
                artPop._cls = Array.from(host.classList).filter((c) => c && !/^hdradio/.test(c));
                artPop.classList.add(...artPop._cls, 'hd-art-tile');
                artPop.classList.remove('floating');
                artPop.dataset.docked = '1';
            }
            applyArtLayout(host);
        } else {
            releaseArtLayout();
            if (artPop.dataset.docked === '1') {
                artPop.classList.remove(...(artPop._cls || []), 'hd-art-tile');
                artPop.style.width = ''; artPop.style.minHeight = ''; artPop.style.removeProperty('margin-left');
                delete artPop.dataset.docked;
            }
            if (artPop.parentElement !== document.body) document.body.appendChild(artPop);
            artPop.classList.add('floating');     // no PS box found: float bottom-left instead
        }
    }

    // ------------------------------------------------------------ enlarged traffic / radar viewer
    let lightbox = null;
    function openLightbox(kind, label) {
        const item = arts[kind];
        if (!item) return;
        if (!lightbox) {
            lightbox = document.createElement('div');
            lightbox.id = 'hdradio-lightbox';
            lightbox.appendChild(document.createElement('img'));
            lightbox.appendChild(document.createElement('div'));
            lightbox.addEventListener('click', closeLightbox);
            document.addEventListener('keydown', (e) => { if (e.key === 'Escape') closeLightbox(); });
            document.body.appendChild(lightbox);
        }
        lightbox.dataset.kind = kind;
        lightbox.firstChild.src = item.src;
        lightbox.firstChild.alt = label;
        lightbox.lastChild.textContent = label + ' \u2014 click anywhere to close';
        lightbox.style.display = 'flex';
    }
    function closeLightbox() {
        if (lightbox) lightbox.style.display = 'none';
    }

    function buildArtPopup() {
        if (artPop || !isMainTunerPage()) return;
        artPop = el('div');
        artPop.id = 'hdradio-art-pop';
        ui.popImg = document.createElement('img');
        ui.popImg.alt = 'Album artwork';
        artPop.appendChild(ui.popImg);
        placeArtPopup();
    }

    function renderArtPopup() {
        if (!artPop) return;
        const artIds = st && st.art_ids ? st.art_ids : {};
        // song/album art when the station sends it for this track, otherwise the station logo
        const kind = ['track', 'logo'].find((k) => arts[k] && artIds[k] && artIds[k] === arts[k].id);
        const item = kind ? arts[kind] : null;
        const show = !!(online && st && st.enabled);   // tile stays up whenever HD is on, even with no picture yet
        if (!show) {
            artPop.classList.remove('show');
            setTimeout(() => {
                if (!artPop.classList.contains('show')) { artPop.style.display = 'none'; releaseArtLayout(); }
            }, 380);
            return;
        }
        placeArtPopup();
        artPop.classList.toggle('has-mark', !!hdMark);
        if (hdMark) artPop.style.setProperty('--hd-mark', 'url("' + hdMark + '")');
        artPop.classList.toggle('playing-hd', st.playing === 'hd');
        artPop.classList.toggle('acquiring', st.acquiring && st.playing !== 'hd');
        artPop.title = (item ? (kind === 'track' ? 'Album artwork' : 'Station logo') : 'HD Radio') +
            (st.playing === 'hd' ? ' \u2014 playing HD' : (st.playing ? ' \u2014 playing analog' : ''));
        if (item) {
            artPop.classList.remove('empty');
            if (ui.popImg.src !== item.src) {
                ui.popImg.src = item.src;
                ui.popImg.classList.remove('hd-spin');
                void ui.popImg.offsetWidth;          // restart the animation
                ui.popImg.classList.add('hd-spin');
            }
        } else {
            artPop.classList.add('empty');           // no picture: empty tile with a faint HD mark
            if (ui.popImg.getAttribute('src')) ui.popImg.removeAttribute('src');
            ui.popImg.classList.remove('hd-spin');
        }
        const wantDisplay = artPop.dataset.docked === '1' ? 'flex' : 'block';
        if (artPop.style.display !== wantDisplay) {
            artPop.style.display = wantDisplay;
            void artPop.offsetWidth;   // let the fade-in run
        }
        artPop.classList.add('show');
    }

    window.addEventListener('resize', () => { if (artPop && artPop.classList.contains('show')) placeArtPopup(); });

    // red banner on the main screen when HD gives up (e.g. 30 s without a signal)
    function showToast(text) {
        let t = document.getElementById('hdradio-toast');
        if (!t) { t = el('div'); t.id = 'hdradio-toast'; document.body.appendChild(t); }
        t.textContent = text;
        t.style.display = 'block';
        clearTimeout(toastTimer);
        toastTimer = setTimeout(() => { t.style.display = 'none'; }, 8000);
    }

    function makeDraggable(box, handle) {
        let ox = 0, oy = 0, dragging = false;
        handle.addEventListener('pointerdown', (e) => {
            if (e.target.closest('button')) return;
            const r = box.getBoundingClientRect();
            dragging = true; ox = e.clientX - r.left; oy = e.clientY - r.top;
            handle.setPointerCapture(e.pointerId);
        });
        handle.addEventListener('pointermove', (e) => {
            if (!dragging) return;
            const x = Math.min(Math.max(0, e.clientX - ox), window.innerWidth - 60);
            const y = Math.min(Math.max(0, e.clientY - oy), window.innerHeight - 40);
            box.style.left = x + 'px'; box.style.top = y + 'px';
            box.style.right = 'auto'; box.style.bottom = 'auto';
        });
        handle.addEventListener('pointerup', () => { dragging = false; });
    }

    // ------------------------------------------------------------ main-UI injection (radiotext + HD badge + dB)
    function isMainTunerPage() {
        // Admin/setup pages don't have the tuner frequency readout
        return !!document.getElementById('data-frequency');
    }

    function ensureHdBadge() {
        // Never inject on admin/setup — that caused the lone "HD" in the middle of the screen
        if (!isMainTunerPage()) {
            const orphan = document.getElementById('hdradio-main-badge');
            if (orphan) orphan.remove();
            return null;
        }
        let badge = document.getElementById('hdradio-main-badge');
        if (!badge) {
            badge = document.createElement('span');
            badge.id = 'hdradio-main-badge';
            badge.style.cssText = [
                'display:none',
                'margin-left:8px',
                'padding:2px 7px',
                'border-radius:4px',
                'font-size:11px',
                'font-weight:800',
                'letter-spacing:.5px',
                'background:#1f9d55',
                'color:#fff',
                'vertical-align:middle',
                'line-height:1.4',
                'white-space:nowrap',
            ].join(';');
            badge.textContent = 'HD';
            const freq = document.getElementById('data-frequency');
            if (freq && freq.parentElement) {
                freq.parentElement.appendChild(badge);
            } else {
                return null; // no safe anchor — never attach to body
            }
        }
        return badge;
    }

    // HD1-HD4 buttons next to the frequency: switch the HD program, greyed out when the station doesn't carry it.
    function ensureHdProgs() {
        const badge = ensureHdBadge();
        if (!badge) return null;
        let box = document.getElementById('hdradio-main-progs');
        if (!box) {
            box = document.createElement('span');
            box.id = 'hdradio-main-progs';
            box.mainBtns = [];
            for (let n = 0; n < 4; n++) {
                const b = document.createElement('button');
                b.type = 'button';
                b.textContent = 'HD' + (n + 1);
                // the surrounding tile has its own click handling; don't let it see ours
                ['click', 'mousedown', 'touchstart'].forEach((ev) => b.addEventListener(ev, (e) => e.stopPropagation()));
                b.addEventListener('click', () => {
                    if (b.disabled || b.classList.contains('active')) return;
                    command('program', { n: n });
                });
                box.appendChild(b);
                box.mainBtns.push(b);
            }
            badge.insertAdjacentElement('afterend', box);
        }
        return box;
    }

    function ensureMerBadge() {
        let mer = document.getElementById('hdradio-main-mer');
        if (!mer) {
            mer = document.createElement('span');
            mer.id = 'hdradio-main-mer';
            mer.style.cssText = [
                'display:none',
                'margin-left:6px',
                'padding:2px 6px',
                'border-radius:4px',
                'font-size:11px',
                'font-weight:600',
                'background:rgba(31,157,85,.25)',
                'color:var(--color-text,#e8e8ee)',
                'vertical-align:middle',
                'white-space:nowrap',
            ].join(';');
            const badge = ensureHdBadge();
            badge.insertAdjacentElement('afterend', mer);
        }
        return mer;
    }

    function rtSpan(id) {
        // Webserver updates $('#data-rt0 span') / $('#data-rt1 span') via a
        // jQuery object cached at page load. We must only edit that <span>,
        // never parent.textContent (that destroys the span and RT dies until refresh).
        const parent = document.getElementById(id);
        if (!parent) return null;
        return parent.querySelector('span');
    }

    function setRtText(id, text) {
        const span = rtSpan(id);
        if (!span) return;
        const next = text || '';
        if (span.textContent !== next) span.textContent = next;
    }

    let rtHold0 = '';
    let rtHold1 = '';
    let rtObs = null;
    function applyRtHold() {
        if (!st || !st.enabled) return;
        setRtText('data-rt0', rtHold0);
        setRtText('data-rt1', rtHold1);
        // Discard the mutation records our own writes just caused, so the observer
        // never re-triggers on us but always reacts to the webserver's RDS paints.
        if (rtObs) rtObs.takeRecords();
    }

    function startRtHold(line0, line1) {
        rtHold0 = line0 || '';
        rtHold1 = line1 || '';
        applyRtHold();
        if (rtObs) return;
        // Put HD text back the moment the webserver overwrites the spans
        rtObs = new MutationObserver(() => {
            if (!st || !st.enabled) {
                stopRtHold();
                return;
            }
            applyRtHold();
        });
        ['data-rt0', 'data-rt1'].forEach((id) => {
            const parent = document.getElementById(id);
            if (parent) rtObs.observe(parent, { childList: true, characterData: true, subtree: true });
        });
    }

    function stopRtHold() {
        if (rtObs) {
            rtObs.disconnect();
            rtObs = null;
        }
        rtHold0 = '';
        rtHold1 = '';
    }

    function clearMainUi() {
        stopRtHold();
        stopFieldHold();
        stopTxTile();
        stopSignalHold();
        const mg = document.getElementById('hdradio-main-gain');   // leftover from v1.1
        if (mg) mg.remove();
        const badge = document.getElementById('hdradio-main-badge');
        if (badge) badge.style.display = 'none';
        const progBox = document.getElementById('hdradio-main-progs');
        if (progBox) progBox.style.display = 'none';
        ['data-rt0', 'data-rt1'].forEach((id) => {
            const sub = document.getElementById('hdradio-' + id);
            if (sub) sub.remove();
        });
        ['data-pi', 'data-picode'].forEach((id) => {
            const el = document.getElementById(id);
            if (el && el.dataset.hdradioOrig != null) {
                el.textContent = el.dataset.hdradioOrig;
                delete el.dataset.hdradioOrig;
            }
        });
        // remove any leftover overlays from older builds
        ['hdradio-main-mer', 'hdradio-signal-mer', 'hdradio-signal-rf', 'hdradio-station-overlay',
         'hdradio-freq-label', 'hdradio-signal-num'].forEach((id) => {
            const el = document.getElementById(id);
            if (el) el.remove();
        });
        document.querySelectorAll('[data-hdradio-hide]').forEach((n) => {
            n.style.display = '';
            delete n.dataset.hdradioHide;
        });
        document.querySelectorAll('[data-hdradio-orig]').forEach((el) => {
            if (el.dataset.hdradioOrig != null) {
                el.textContent = el.dataset.hdradioOrig;
                delete el.dataset.hdradioOrig;
            }
        });
    }

    function setFrequencyDisplay(khz) {
        // Only fill if the main frequency readout is empty. With rtl_xdrd park
        // mode the webserver keeps updating FREQUENCY itself — overwriting
        // causes flicker between "104.700" and "104.7".
        if (khz == null || isNaN(Number(khz))) return;
        const mhz = (Number(khz) / 1000).toFixed(1);
        const candidates = [
            document.getElementById('data-frequency'),
            document.querySelector('.data-frequency'),
        ].filter(Boolean);

        let anyVisible = false;
        candidates.forEach((el) => {
            const t = (el.textContent || '').trim();
            // Already showing a number (any format) → leave it alone
            if (t && /\d/.test(t)) {
                anyVisible = true;
                return;
            }
            if (el.dataset.hdradioOrig == null) {
                el.dataset.hdradioOrig = el.textContent || '';
            }
            el.textContent = mhz;
            anyVisible = true;
        });
        if (anyVisible) {
            const fl = document.getElementById('hdradio-freq-label');
            if (fl) fl.style.display = 'none';
            return;
        }

        // Fallback label only when nothing else shows the frequency
        let fl = document.getElementById('hdradio-freq-label');
        if (!fl) {
            fl = document.createElement('span');
            fl.id = 'hdradio-freq-label';
            fl.style.cssText = 'margin-left:8px;font-size:16px;font-weight:700;vertical-align:middle;white-space:nowrap;';
            const badge = document.getElementById('hdradio-main-badge');
            if (badge && badge.parentElement) badge.parentElement.insertBefore(fl, badge);
            else document.body.appendChild(fl);
        }
        fl.textContent = mhz + ' MHz';
        fl.style.display = 'inline-block';
    }

    function getMer() {
        if (!st) return null;
        if (st.mer_lo != null && st.mer_hi != null) {
            const a = Number(st.mer_lo), b = Number(st.mer_hi);
            if (!isNaN(a) && !isNaN(b)) return (a + b) / 2;
        }
        if (st.mer_lo != null && !isNaN(Number(st.mer_lo))) return Number(st.mer_lo);
        if (st.mer_hi != null && !isNaN(Number(st.mer_hi))) return Number(st.mer_hi);
        if (st.mer != null && !isNaN(Number(st.mer))) return Number(st.mer);
        return null;
    }

    function setStationName(text) {
        // Try several common places the webserver shows the station / PS name
        const candidates = [
            document.getElementById('data-station-name'),
            document.getElementById('data-ps'),
            document.getElementById('data-pi'),
            document.querySelector('.data-station-name'),
            document.querySelector('.station-name'),
        ].filter(Boolean);

        if (candidates.length) {
            candidates.forEach((el) => {
                if (el.dataset.hdradioOrig == null) {
                    el.dataset.hdradioOrig = el.textContent || '';
                }
                el.textContent = text || '';
                el.style.display = text ? '' : el.style.display;
            });
            document.getElementById('hdradio-station-overlay')?.remove();
            return;
        }

        // Fallback: station label next to the HD badge / frequency
        let ov = document.getElementById('hdradio-station-overlay');
        if (!text) {
            if (ov) ov.style.display = 'none';
            return;
        }
        if (!ov) {
            ov = document.createElement('span');
            ov.id = 'hdradio-station-overlay';
            ov.style.cssText = [
                'display:inline-block',
                'margin-left:8px',
                'font-size:14px',
                'font-weight:700',
                'color:var(--color-main-bright,#3ddc84)',
                'vertical-align:middle',
                'white-space:nowrap',
            ].join(';');
            const badge = document.getElementById('hdradio-main-badge');
            if (badge && badge.parentElement) {
                badge.parentElement.appendChild(ov);
            } else {
                const freq = document.getElementById('data-frequency');
                if (freq && freq.parentElement) freq.parentElement.appendChild(ov);
                else document.body.appendChild(ov);
            }
        }
        ov.textContent = text;
        ov.style.display = 'inline-block';
    }

    function setPiCode(text) {
        // Write into the main PI CODE field only (no floating overlays)
        const candidates = [
            document.getElementById('data-pi'),
            document.getElementById('data-picode'),
            document.querySelector('.data-pi'),
        ].filter(Boolean);
        candidates.forEach((el) => {
            if (el.dataset.hdradioOrig == null) {
                el.dataset.hdradioOrig = el.textContent || '';
            }
            el.textContent = text || '';
        });
    }

    // ------------------------------------------------------------ "HD on" button on the main screen
    // Goes into the empty cell next to the Frequency control (found from the frequency field).
    function isEmptyCell(n) {
        return !!n && (n.textContent || '').trim() === '' && !n.querySelector('input,button,canvas,img,svg,select');
    }

    function findMainBtnHost() {
        const inp = document.getElementById('commandinput');
        if (!inp) return null;
        let node = inp.parentElement;        // the < [Frequency] > group
        const group = node;
        while (node && node !== document.body) {
            const prev = node.previousElementSibling;
            if (isEmptyCell(prev)) return { host: prev, before: null };
            node = node.parentElement;
        }
        return group && group.parentElement ? { host: group.parentElement, before: group } : null;
    }

    function renderMainButton() {
        let b = document.getElementById('hdradio-main-btn');
        if (!isMainTunerPage()) { if (b) b.remove(); return; }
        if (!b || !b.isConnected) {
            const spot = findMainBtnHost();
            if (!spot) return;
            b = document.createElement('button');
            b.id = 'hdradio-main-btn';
            b.type = 'button';
            b.addEventListener('click', () => {
                if (st && st.enabled) command('disable');
                else command('enable', { khz: displayedKhz(), program: st ? st.program : 0 });
            });
            if (spot.before) spot.host.insertBefore(b, spot.before);
            else {
                const cs = getComputedStyle(spot.host);
                if (cs.display !== 'flex') { spot.host.style.display = 'flex'; }
                spot.host.style.alignItems = 'center';
                spot.host.appendChild(b);
            }
        }
        const enabled = !!(st && st.enabled);
        const locked = enabled && (st.status === 'locked' || st.synced === true || !!st.station || !!st.title);
        const canControl = online && !readOnly;
        b.textContent = !online ? 'HD offline' : (!enabled ? 'Turn HD on' : (locked ? 'HD on' : 'HD searching\u2026'));
        b.title = enabled ? 'Click to turn HD off' : 'Click to turn HD on';
        b.classList.toggle('on', enabled && locked);
        b.classList.toggle('searching', enabled && !locked);
        b.disabled = !canControl;
    }

    // ------------------------------------------------------------ show HD MER in the main signal readout
    let sigObs = null;
    let sigObsCard = null;
    let merPeak = null;
    let merPeakKey = '';
    const sigOrig = new Map();

    function signalCard() {
        const n = document.getElementById('data-signal');
        if (!n) return null;
        return n.closest('.panel-33, .panel-50, .panel-75, .panel-100') || n.parentElement;
    }

    function applySignal() {
        if (!online || !st || !st.enabled) return;
        const card = signalCard();
        if (!card) return;
        const mer = getMer();
        const key = st.freq_khz + ':' + st.program;
        if (key !== merPeakKey) { merPeakKey = key; merPeak = null; }
        if (mer != null && (merPeak == null || mer > merPeak)) merPeak = mer;

        const num = document.getElementById('data-signal');
        const dec = document.getElementById('data-signal-decimal');
        if (mer == null) {
            if (num && num.textContent !== '--') num.textContent = '--';
            if (dec && dec.textContent) dec.textContent = '';
        } else {
            const [whole, fraction] = mer.toFixed(1).split('.');
            if (dec) {
                const prefix = /^\d/.test((dec.textContent || '').trim()) ? '' : '.';
                if (num && num.textContent !== whole) num.textContent = whole;
                if (dec.textContent !== prefix + fraction) dec.textContent = prefix + fraction;
            } else if (num && num.textContent !== whole + '.' + fraction) {
                num.textContent = whole + '.' + fraction;
            }
        }

        const highest = document.getElementById('data-signal-highest');
        if (highest) {
            const peakText = merPeak == null ? '--' : merPeak.toFixed(1);
            Array.from(highest.childNodes).filter((n) => n.nodeType === Node.TEXT_NODE).forEach((n) => {
                const next = n.nodeValue.replace(/-?\d+(\.\d+)?|--/, peakText);
                if (next !== n.nodeValue) n.nodeValue = next;
            });
        }
        const walker = document.createTreeWalker(card, NodeFilter.SHOW_TEXT);
        const textNodes = [];
        let textNode;
        while ((textNode = walker.nextNode())) textNodes.push(textNode);
        for (const node of sigOrig.keys()) if (!node.isConnected) sigOrig.delete(node);
        textNodes.forEach((n) => {
            const original = n.nodeValue;
            let updated = original.replace(/\bSNR\b/g, 'MER');
            if (/^\s*(dBf|dB[\u00b5\u03bcu]V|dBm)\s*$/i.test(original)) {
                updated = original.replace(/dBf|dB[\u00b5\u03bcu]V|dBm/i, 'dB MER');
            }
            if (updated !== original) {
                if (!sigOrig.has(n)) sigOrig.set(n, original);
                n.nodeValue = updated;
            }
        });

    }

    function startSignalHold() {
        const card = signalCard();
        if (!card) return;
        applySignal();
        if (sigObs && sigObsCard === card) return;
        if (sigObs) sigObs.disconnect();
        sigObsCard = card;
        // Reapply MER after the webserver repaints its native signal readout.
        sigObs = new MutationObserver(() => {
            if (!online || !st || !st.enabled) { stopSignalHold(); return; }
            applySignal();
        });
        sigObs.observe(card, { childList: true, characterData: true, subtree: true });
    }

    function stopSignalHold() {
        if (sigObs) { sigObs.disconnect(); sigObs = null; sigObsCard = null; }
        sigOrig.forEach((original, node) => { if (node.isConnected) node.nodeValue = original; });
        sigOrig.clear();
        merPeak = null;
        merPeakKey = '';
    }

    // ------------------------------------------------------------ PS / PI / transmitter tile while HD is on
    // With HD on, rtl_xdrd no longer owns the dongle, so the webserver stops getting RDS and its own
    // station lookup goes blank. We write the values we have and put them back whenever the webserver repaints.
    const TX_FIELDS = ['data-station-name', 'data-station-city', 'data-station-itu', 'data-station-erp',
                       'data-station-pol', 'data-station-distance', 'data-station-azimuth'];
    const fieldHold = new Map();
    let fieldObs = null;
    let warnedMissing = false;

    function writeField(id, text) {
        const e = document.getElementById(id);
        if (!e) return;
        if (e.dataset.hdradioOrig == null) e.dataset.hdradioOrig = e.textContent || '';
        if (e.textContent !== text) e.textContent = text;
    }

    function applyFields() {
        if (!st || !st.enabled) return;
        fieldHold.forEach((text, id) => writeField(id, text));
        if (ident.tx) {   // the webserver hides the transmitter tile when it has no match
            const box = document.getElementById('data-station-container');
            if (box && box.style.display === 'none') { box.style.display = ''; box.dataset.hdradioHide = '1'; }
        }
        if (fieldObs) fieldObs.takeRecords();
    }

    function holdFields(map) {
        fieldHold.clear();
        map.forEach((text, id) => fieldHold.set(id, text));
        applyFields();
        if (!fieldObs) {
            fieldObs = new MutationObserver(() => {
                if (!st || !st.enabled) { stopFieldHold(); return; }
                applyFields();
            });
        } else {
            fieldObs.disconnect();
        }
        fieldHold.forEach((_, id) => {
            const e = document.getElementById(id);
            if (e) fieldObs.observe(e, { childList: true, characterData: true, subtree: true });
        });
        if (!warnedMissing) {
            const missing = ['data-ps', 'data-pi'].filter((id) => !document.getElementById(id));
            if (missing.length) { warnedMissing = true; console.warn('[hdradio] webserver elements not found:', missing.join(', ')); }
        }
    }

    function stopFieldHold() {
        if (fieldObs) { fieldObs.disconnect(); fieldObs = null; }
        fieldHold.clear();   // values themselves are restored by clearMainUi via data-hdradio-orig
    }

    // ------------------------------------------------------------ transmitter tile (the panel next to RADIOTEXT)
    // Found by position, so it doesn't depend on the webserver's element IDs. While HD is on we hide the
    // tile's own (empty) contents and draw ours; clearMainUi() puts everything back.
    const PANEL_SEL = '.panel-33, .panel-50, .panel-75, .panel-100';
    let txObs = null;
    let txTile = null;

    function findTxTile() {
        const c = document.getElementById('data-station-container');
        if (c) return c.closest(PANEL_SEL) || c;
        const rt = document.getElementById('data-rt0');
        const panel = rt && rt.closest(PANEL_SEL);
        const next = panel && panel.nextElementSibling;
        return next && next.id !== 'hdradio-art-pop' ? next : null;
    }

    function txLines() {
        const t = ident.tx;
        if (t) {
            const where = t.itu ? t.city + ' [' + t.itu + ']' : t.city;
            const bits = [];
            if (t.erp !== '') bits.push(t.erp + ' kW' + (t.pol ? ' [' + t.pol + ']' : ''));
            if (t.distance != null) bits.push(t.distance + ' km');
            if (t.azimuth != null) bits.push(t.azimuth + '\u00b0');
            return [t.station || (st.station || ''), where, bits.join(' \u2022 ')];
        }
        // no database match: show what the HD signal itself tells us
        const bits = [];
        if (st.country) bits.push(st.country + (st.fcc_id ? ' \u2022 FCC #' + st.fcc_id : ''));
        if (st.bitrate) bits.push(st.bitrate.toFixed(0) + ' kbps');
        return [(st.station || '').trim(), (st.slogan || '').trim(), bits.join(' \u2022 ')];
    }

    function applyTxTile() {
        const tile = txTile;
        if (!tile || !st || !st.enabled) return;
        const lines = txLines();
        if (!lines[0] && !lines[1] && !lines[2]) { removeTxBox(); return; }
        if (tile.style.display === 'none') { tile.style.display = ''; tile.dataset.hdradioHide = '1'; }
        let box = document.getElementById('hdradio-tx');
        if (!box || box.parentElement !== tile) {
            if (box) box.remove();
            box = document.createElement('div');
            box.id = 'hdradio-tx';
            box.style.cssText = 'display:flex;flex-direction:column;align-items:center;justify-content:center;' +
                'gap:6px;width:100%;min-height:100%;box-sizing:border-box;padding:10px;text-align:center';
            for (const css of ['font-size:22px;color:var(--color-4,#4fb28a);line-height:1.2',
                               'font-size:14px;font-weight:600;line-height:1.2',
                               'font-size:12px;opacity:.85;line-height:1.2']) {
                const d = document.createElement('div');
                d.style.cssText = css;
                box.appendChild(d);
            }
            tile.appendChild(box);
        }
        Array.from(tile.children).forEach((ch) => {
            if (ch === box) return;
            if (ch.style.display !== 'none') { ch.dataset.hdradioHide = '1'; ch.style.display = 'none'; }
        });
        lines.forEach((text, i) => { if (box.children[i].textContent !== text) box.children[i].textContent = text; });
    }

    function removeTxBox() {
        const box = document.getElementById('hdradio-tx');
        if (box) box.remove();
    }

    function updateTxTile() {
        const tile = findTxTile();
        if (!tile) return;
        if (tile !== txTile && txObs) { txObs.disconnect(); txObs = null; }
        txTile = tile;
        applyTxTile();
        if (!txObs) {
            txObs = new MutationObserver(() => {
                if (!st || !st.enabled) { stopTxTile(); return; }
                applyTxTile();
                txObs.takeRecords();
            });
            txObs.observe(tile, { childList: true, attributes: true, subtree: true, attributeFilter: ['style', 'class'] });
        }
        txObs.takeRecords();
    }

    function stopTxTile() {
        if (txObs) { txObs.disconnect(); txObs = null; }
        removeTxBox();
        txTile = null;
    }

    // US call letters -> PI (WMJJ -> 754B). Used when no analog PI has been decoded yet.
    function piFromCall(name) {
        const m = /^\s*([KW])([A-Z])([A-Z])([A-Z])(?:-(?:FM|HD\d?))?\s*$/i.exec(String(name || ''));
        if (!m) return '';
        const c = (ch) => ch.toUpperCase().charCodeAt(0) - 65;
        const v = (m[1].toUpperCase() === 'K' ? 0x1000 : 0x54A8) + c(m[2]) * 676 + c(m[3]) * 26 + c(m[4]);
        return v.toString(16).toUpperCase().padStart(4, '0');
    }

    let lastPiLog = '';
    function updateIdentFields() {
        const m = new Map();
        const pi = ident.pi || st.analog_pi || piFromCall(st.station) || piFromCall(st.analog_ps);
        const dbg = 'pi=' + pi + ' (server:' + ident.pi + ' rds:' + st.analog_pi + ' station:' + st.station + ' ps:' + st.analog_ps + ') tx:' + !!ident.tx + ' el:' + !!document.getElementById('data-pi');
        if (dbg !== lastPiLog) { lastPiLog = dbg; console.info('[hdradio] ' + dbg); }
        const ps = (st.analog_ps || '').trim() || (st.station || '').trim();
        if (ps) m.set('data-ps', ps);
        if (pi) m.set('data-pi', pi);
        holdFields(m);
        updateTxTile();
    }

    let lastGoodTitle = '';
    let lastGoodTitleAt = 0;

    function updateMainUi() {
        const enabled = !!(st && st.enabled);
        const locked = enabled && st && (
            st.status === 'locked' ||
            st.synced === true ||
            !!st.station ||
            !!st.title
        );

        if (!online || !enabled) {
            clearMainUi();
            return;
        }
        // Don't touch DOM on admin/setup pages
        if (!isMainTunerPage()) {
            clearMainUi();
            return;
        }

        // HD1–HD4 badge next to frequency (main tuner page only)
        const badge = ensureHdBadge();
        const prog = (st.program != null) ? (st.program + 1) : 1;
        if (badge) {
            badge.textContent = 'HD' + prog;
            badge.style.display = 'none';          // replaced by the clickable HD1-HD4 buttons below
            badge.style.background = locked ? '#1f9d55' : '#c27c0e';
        }
        const progBox = ensureHdProgs();
        if (progBox) {
            const known = Object.keys(st.programs || {});
            const canSwitch = online && !readOnly;
            let shown = 0;
            progBox.mainBtns.forEach((b, n) => {
                const type = st.programs ? st.programs[String(n)] : '';
                const active = st.program === n;
                // only channels this station broadcasts; until it reports its list, just the one we're on
                const carried = known.length === 0 ? active : (String(n) in st.programs || active);
                b.style.display = carried ? '' : 'none';
                if (carried) shown++;
                b.classList.toggle('active', active);
                b.classList.toggle('unlocked', active && !locked);
                b.disabled = !active && !canSwitch;
                b.title = type ? 'HD' + (n + 1) + ' \u2014 ' + type : 'HD' + (n + 1);
            });
            progBox.style.gridTemplateColumns = 'repeat(' + (shown >= 3 ? 2 : Math.max(shown, 1)) + ',auto)';
            progBox.style.display = 'inline-grid';
        }

        startSignalHold();

        // Radiotext — hold against webserver's ~75ms RDS paint while HD is on
        const station = (st.station || '').trim();
        const slogan = (st.slogan || '').trim();
        // Grace period so a momentarily-empty title between updates doesn't flip the line
        let title = (st.synced || st.audio_mode === 'digital') ? (st.title || '').trim() : '';
        if (!title && analogFallback(st)) title = (st.analog_rt || '').trim();
        if (title) { lastGoodTitle = title; lastGoodTitleAt = Date.now(); }
        else if (Date.now() - lastGoodTitleAt < 4000) title = lastGoodTitle;
        const artist = (st.synced || st.audio_mode === 'digital') ? [st.artist, st.album].filter(Boolean).join(' — ') : '';
        const stationLine = [station, slogan].filter(Boolean).join(' · ');

        let line0 = '';
        let line1 = '';
        if (title) line0 = title;
        else if (analogFallback(st) && st.analog_rt) line0 = st.analog_rt;
        else if (slogan) line0 = slogan;
        else if (station) line0 = station + ' · HD' + prog;
        else if (enabled) line0 = locked ? 'HD Radio' : 'Searching for HD…';

        if (artist) line1 = artist;
        else if (analogFallback(st) && st.analog_ps) line1 = st.analog_ps + (st.analog_stereo ? ' · FM stereo' : ' · FM mono');
        else if (stationLine) line1 = stationLine;

        startRtHold(line0, line1);
        setRtText('data-rt0', line0);
        setRtText('data-rt1', line1);

        updateIdentFields();
    }

    function render() {
        if (btn) {
            btn.classList.toggle('hd-on', !!(st && st.enabled));
            btn.classList.toggle('has-mark', !!hdMark);
            if (hdMark) btn.style.setProperty('--hd-mark', 'url("' + hdMark + '")');
        }
        updateMainUi();
        renderArtPopup();
        renderMainButton();
        if (st && st.error && st.error !== lastErr && isMainTunerPage()) showToast('HD Radio: ' + st.error);
        lastErr = st ? (st.error || '') : '';
        if (!panel) return;

        const status = !online ? 'offline' : (st ? st.status : 'off');
        ui.pill.textContent = status;
        ui.pill.className = 'hd-pill ' + status;

        const enabled = !!(st && st.enabled);
        const canControl = online && !readOnly;
        ui.toggle.textContent = enabled ? 'Turn HD off' : 'Turn HD on';
        ui.toggle.classList.toggle('on', enabled);
        ui.toggle.disabled = !canControl;
        ui.audioMode.value = st ? st.audio_mode : 'auto';
        ui.audioMode.disabled = !canControl;

        const known = st ? Object.keys(st.programs || {}) : [];
        ui.progs.forEach((b, n) => {
            const type = st && st.programs ? st.programs[String(n)] : '';
            b.classList.toggle('active', !!st && st.program === n);
            b.title = type || '';
            // once the station has told us its programs, grey out the ones it doesn't carry
            b.disabled = !canControl || (enabled && known.length > 0 && !(String(n) in st.programs));
        });

        const artIds = st && st.art_ids ? st.art_ids : {};
        const showImage = (kind, image, group) => {
            const item = arts[kind];
            const visible = !!(item && st && st.enabled && artIds[kind] && artIds[kind] === item.id);
            if (visible) { if (image.src !== item.src) image.src = item.src; }
            else if (image.getAttribute('src')) image.removeAttribute('src');
            group.style.display = visible ? 'flex' : 'none';
        };
        showImage('logo', ui.logo, ui.logoGroup);
        showImage('track', ui.track, ui.trackGroup);
        showImage('traffic', ui.traffic, ui.trafficGroup);
        showImage('radar', ui.radar, ui.radarGroup);
        // keep an open enlarged map in step with its source (or close it when the image goes away)
        if (lightbox && lightbox.style.display === 'flex') {
            const cur = arts[lightbox.dataset.kind];
            if (cur && st && st.enabled) lightbox.firstChild.src = cur.src; else closeLightbox();
        }

        renderGain(ui.gain, true);

        if (!online || !st) {
            ui.station.textContent = online ? '' : 'HD server not reachable';
            [ui.slogan, ui.title, ui.artist, ui.info, ui.msg, ui.err].forEach((e) => { e.textContent = ''; });
            ui.merBar.style.width = '0'; ui.merVal.textContent = '';
            return;
        }

        const usingAnalog = enabled && st.audio_mode === 'auto' && st.program === 0 && (!st.synced || !st.audio);
        ui.station.textContent = st.station || (usingAnalog && st.analog_ps ? st.analog_ps : (enabled ? 'Searching for HD signal\u2026' : ''));
        ui.slogan.textContent = st.slogan || '';
        const digitalMetadata = st.synced || st.audio_mode === 'digital';
        ui.title.textContent = digitalMetadata ? st.title : (analogFallback(st) ? st.analog_rt : '');
        ui.artist.textContent = (digitalMetadata ? [st.artist, st.album].filter(Boolean).join(' \u2014 ') : '') ||
            (analogFallback(st) && st.analog_ps ? st.analog_ps + (st.analog_stereo ? ' · FM stereo' : ' · FM mono') : '');

        const mer = getMer();
        ui.merBar.style.width = mer == null ? '0' : Math.max(0, Math.min(100, (mer / 20) * 100)) + '%';
        ui.merVal.textContent = mer == null ? '' : mer.toFixed(1) + ' dB';

        const bits = [(st.freq_khz / 1000).toFixed(1) + ' MHz'];
        if (enabled && st.playing) bits.push(st.playing === 'hd' ? 'Playing HD' : 'Playing analog');
        if (st.bitrate) bits.push(st.bitrate.toFixed(0) + ' kbps');
        if (st.country) bits.push(st.country + (st.fcc_id ? ' #' + st.fcc_id : ''));
        ui.info.textContent = bits.join(' \u00b7 ');
        ui.msg.textContent = st.message || '';
        ui.err.textContent = st.error || (readOnly ? 'Control is disabled on this server' : '');
    }

    function togglePanel() {
        panel.style.display = panel.style.display === 'block' ? 'none' : 'block';
        if (panel.style.display === 'block') { send({ kind: 'hello' }); render(); }
    }

    // ------------------------------------------------------------ button placement
    function isAdminOrSetupPage() {
        const path = (location.pathname || '') + (location.hash || '');
        if (/setup|admin|settings|config/i.test(path)) return true;
        if (document.querySelector('#setup, .setup-page, #setup-panel, .admin-panel')) return true;
        // Main tuner has frequency/PS; setup does not
        if (!document.getElementById('data-frequency') && !document.getElementById('data-ps')) return true;
        return false;
    }

    function fallbackButton() {
        if (isAdminOrSetupPage()) return;
        document.getElementById('hdradio-fallback-btn')?.remove();
        btn = el('button', '', 'HD');
        btn.id = 'hdradio-fallback-btn';
        btn.addEventListener('click', togglePanel);
        document.body.appendChild(btn);
    }

    function installButton() {
        if (isAdminOrSetupPage()) return;
        let tries = 0;
        const timer = setInterval(() => {
            if (isAdminOrSetupPage()) {
                clearInterval(timer);
                document.getElementById('hdradio-fallback-btn')?.remove();
                return;
            }
            tries++;
            if (typeof window.addIconToPluginPanel === 'function' && !document.getElementById(BTN_ID)) {
                try { window.addIconToPluginPanel(BTN_ID, 'HD', 'solid', 'tower-broadcast', 'HD Radio'); } catch (e) { /* fall through */ }
            }
            const found = document.getElementById(BTN_ID);
            if (found) {
                clearInterval(timer);
                btn = found;
                btn.addEventListener('click', togglePanel);
                render();
            } else if (tries > 40) {
                clearInterval(timer);
                fallbackButton();
            }
        }, 250);
    }

    function init() {
        // Setup/admin: strip any leftover HD UI and do nothing else
        if (isAdminOrSetupPage()) {
            document.getElementById('hdradio-fallback-btn')?.remove();
            document.getElementById('hdradio-panel')?.remove();
            document.getElementById('hdradio-main-badge')?.remove();
            document.getElementById('hdradio-main-progs')?.remove();
            return;
        }
        buildPanel();
        installButton();
        connect();
    }

    if (document.readyState === 'loading') document.addEventListener('DOMContentLoaded', init);
    else init();
})();
