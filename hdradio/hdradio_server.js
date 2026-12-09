/*
 * HD Radio plugin - server half (runs inside the FM-DX Webserver Node process).
 *
 *   browsers <--/data_plugins websocket--> this file <--JSON lines over TCP--> hd_server.py
 *
 * Browsers never talk to hd_server.py directly. Only a small allowlist of commands
 * (enable / disable / program / tune / gain) is ever forwarded, with validated arguments.
 * HD program indexes are zero-based and cover HD1 through HD4.
 *
 * Config: plugins_configs/hdradio.json (created on first start)
 *   hdServerHost / hdServerPort : where hd_server.py listens (default 127.0.0.1:7374)
 *   allowControl                : false = panel is read-only for everybody
 *   allowGainControl            : false = listeners cannot change the RF gain / auto-gain mode
 *                                 (applies to both the HD gain and the analog gain)
 *   xdrdHost / xdrdPort / xdrdPassword : where rtl_xdrd.py listens, used for the ANALOG gain
 *                                 (HD off). Defaults to the webserver's own xdrd settings from
 *                                 config.json, else 127.0.0.1:7373 with password 12345678.
 *                                 Set xdrdPort to 0 to disable analog gain control.
 *
 * Analog gain: while HD is off the dongle belongs to rtl_xdrd.py, so this file keeps a second,
 * control-only connection to it and speaks its lowercase "g" command (gauto / gmanual / g<dB>).
 * Requests are ignored while HD is on; the HD gain slider covers that case.
 *
 * Communication with browsers uses the internal plugins_api (getPluginsWss) when available,
 * so we do not need a session cookie. Falls back to a WebSocket client only if the API is missing.
 */
'use strict';

const net = require('net');
const fs = require('fs');
const path = require('path');
const crypto = require('crypto');

const TAG = '[hdradio]';
const CONFIG_DIR = path.join(__dirname, '..', 'plugins_configs');
const CONFIG_FILE = path.join(CONFIG_DIR, 'hdradio.json');
const DEFAULTS = {
    hdServerHost: '127.0.0.1',
    hdServerPort: 7374,
    allowControl: true,
    allowGainControl: true,
};
const BROADCAST = '255.255.255.255';
// HD logo (transparent PNG): next to this file, or in plugins_configs
const MARK_FILES = [path.join(__dirname, 'hd-logo.png'), path.join(CONFIG_DIR, 'hd-logo.png')];
const MAX_HD_LINE = 600000;

function loadConfig() {
    try {
        if (!fs.existsSync(CONFIG_DIR)) fs.mkdirSync(CONFIG_DIR, { recursive: true });
        if (!fs.existsSync(CONFIG_FILE)) {
            fs.writeFileSync(CONFIG_FILE, JSON.stringify(DEFAULTS, null, 2));
        }
        return Object.assign({}, DEFAULTS, JSON.parse(fs.readFileSync(CONFIG_FILE, 'utf8')));
    } catch (e) {
        console.error(TAG, 'could not read config, using defaults:', e.message);
        return Object.assign({}, DEFAULTS);
    }
}

function findMainConfig() {
    const candidates = [
        path.join(__dirname, '..', 'config.json'),
        path.join(__dirname, '..', '..', 'config.json'),
        path.join(process.cwd(), 'config.json'),
    ];
    for (const p of candidates) {
        try {
            if (fs.existsSync(p)) return JSON.parse(fs.readFileSync(p, 'utf8'));
        } catch (e) { /* next */ }
    }
    return {};
}

function mainXdrd() {
    const main = findMainConfig();
    return (main && main.xdrd) || {};
}

const cfg = loadConfig();
{
    let fileCfg = {};
    try { fileCfg = JSON.parse(fs.readFileSync(CONFIG_FILE, 'utf8')); } catch (e) { /* defaults */ }
    const mx = mainXdrd();
    if (fileCfg.xdrdHost === undefined) cfg.xdrdHost = (typeof mx.ip === 'string' && mx.ip) || '127.0.0.1';
    if (fileCfg.xdrdPort === undefined) cfg.xdrdPort = Number.isInteger(Number(mx.port)) && Number(mx.port) > 0 ? Number(mx.port) : 7373;
    if (fileCfg.xdrdPassword === undefined) cfg.xdrdPassword = (typeof mx.password === 'string' && mx.password) || '12345678';
}

let lastState = null;
let hdOnline = false;
let tcp = null;
let lastArts = {};
let analog = { online: false, mode: 'auto', db: null, last: null, gains: [] };
let xdrd = null;


// ---- station identity while HD is on (PI code + transmitter lookup) -----------
// With HD on the dongle belongs to hd_server.py, so rtl_xdrd (and therefore the webserver) no longer
// sees RDS. PI comes from the analog RDS hd_server.py decodes; if that has not arrived yet it is
// derived from the US call letters in the HD station name (WMJJ-FM -> 754B). The transmitter tile
// is filled from the same maps.fmdx.org database the webserver itself uses.
let ident = { pi: '', pi_src: '', tx: null };
let identKey = '';
const txCache = new Map();          // freq kHz -> { at, data }
const TX_CACHE_MS = 10 * 60 * 1000;

function piFromCall(name) {
    const m = /^\s*([KW])([A-Z])([A-Z])([A-Z])(?:-(?:FM|HD\d?))?\s*$/i.exec(String(name || ''));
    if (!m) return '';
    const base = m[1].toUpperCase() === 'K' ? 0x1000 : 0x54A8;
    const c = (ch) => ch.toUpperCase().charCodeAt(0) - 65;
    return (base + c(m[2]) * 676 + c(m[3]) * 26 + c(m[4])).toString(16).toUpperCase().padStart(4, '0');
}

function currentPi(s) {
    if (!s) return { pi: '', src: '' };
    const a = typeof s.analog_pi === 'string' ? s.analog_pi.toUpperCase() : '';
    if (/^[0-9A-F]{4}$/.test(a)) return { pi: a, src: 'rds' };
    const c = piFromCall(s.station);
    return c ? { pi: c, src: 'call' } : { pi: '', src: '' };
}

function qth() {
    const id = (findMainConfig().identification) || {};
    const lat = parseFloat(id.lat), lon = parseFloat(id.lon);
    return Number.isFinite(lat) && Number.isFinite(lon) ? { lat, lon } : null;
}

function geo(a, lat, lon) {
    const R = Math.PI / 180;
    const dLat = (lat - a.lat) * R, dLon = (lon - a.lon) * R;
    const h = Math.sin(dLat / 2) ** 2 + Math.cos(a.lat * R) * Math.cos(lat * R) * Math.sin(dLon / 2) ** 2;
    const dist = 2 * 6371 * Math.asin(Math.min(1, Math.sqrt(h)));
    const y = Math.sin(dLon) * Math.cos(lat * R);
    const x = Math.cos(a.lat * R) * Math.sin(lat * R) - Math.sin(a.lat * R) * Math.cos(lat * R) * Math.cos(dLon);
    return { dist: Math.round(dist), az: Math.round((Math.atan2(y, x) / R + 360) % 360) };
}

async function getJson(url) {
    const res = await fetch(url, { signal: AbortSignal.timeout(20000), headers: { 'User-Agent': 'fm-dx-hdradio-plugin' } });
    if (!res.ok) throw new Error('HTTP ' + res.status + ' for ' + url);
    return res.json();
}

function* eachStation(data) {
    const locs = data && data.locations;
    const list = Array.isArray(locs) ? locs : Object.values(locs || {});
    for (const city of list) {
        for (const st of (city && city.stations) || []) yield { city, st };
    }
}

// Per-frequency query first (small); if that returns nothing usable, the bulk query around the tuner.
async function fetchFreq(khz) {
    const hit = txCache.get(khz);
    if (hit && Date.now() - hit.at < TX_CACHE_MS) return hit.data;
    const mhz = (khz / 1000).toFixed(1);
    let data = null;
    try {
        data = await getJson('https://maps.fmdx.org/api/?freq=' + mhz);
    } catch (e) {
        console.error(TAG, 'freq query failed:', e.message);
    }
    if (!data || [...eachStation(data)].length === 0) {
        const here = qth();
        if (here) {
            try { data = await getJson('https://maps.fmdx.org/api/?qth=' + here.lat + ',' + here.lon); }
            catch (e) { console.error(TAG, 'qth query failed:', e.message); }
        } else {
            console.error(TAG, 'no identification.lat/lon in config.json - cannot use the qth query');
        }
    }
    if (data) txCache.set(khz, { at: Date.now(), data: data });
    return data;
}

async function lookupTx(khz, pi, key) {
    let tx = null;
    try {
        const data = await fetchFreq(khz);
        const here = qth();
        const mhz = khz / 1000;
        const call = String((lastState && lastState.station) || '').toUpperCase().replace(/-(FM|HD\d?)$/, '').trim();
        let seen = 0, onFreq = 0, best = null, bestScore = -1;
        for (const { city, st } of eachStation(data)) {
            seen++;
            if (st.freq !== undefined && Math.abs(Number(st.freq) - mhz) > 0.05) continue;   // bulk data holds every frequency
            onFreq++;
            const piHit = String(st.pi || '').toUpperCase() === pi;
            const nameHit = call.length >= 3 && String(st.station || '').toUpperCase().replace(/-(FM|HD\d?)$/, '').trim() === call;
            if (!piHit && !nameHit) continue;
            const g = here ? geo(here, Number(city.lat), Number(city.lon)) : { dist: null, az: null };
            const score = (piHit ? 2 : 0) + (nameHit ? 1 : 0);
            const closer = best && g.dist != null && best.distance != null && g.dist < best.distance;
            if (score > bestScore || (score === bestScore && closer)) {
                bestScore = score;
                best = {
                    station: String(st.station || ''),
                    city: String(city.name || ''),
                    itu: [city.state, city.itu].filter(Boolean).join(', '),
                    erp: st.erp != null ? String(st.erp) : '',
                    pol: String(st.pol || ''),
                    distance: g.dist,
                    azimuth: g.az,
                };
            }
        }
        tx = best;
        console.log(TAG, 'tx lookup ' + mhz.toFixed(1) + ' MHz PI ' + pi + ': ' + seen + ' db stations, ' + onFreq +
                    ' on frequency -> ' + (tx ? tx.station + ', ' + tx.city : 'no match'));
    } catch (e) {
        console.error(TAG, 'transmitter lookup failed:', e && e.message ? e.message : e);
    }
    if (key === identKey) { ident.tx = tx; broadcastStatus(); }
}

function refreshIdent() {
    if (!lastState || !lastState.enabled) { ident = { pi: '', pi_src: '', tx: null }; identKey = ''; return; }
    const r = currentPi(lastState);
    ident.pi = r.pi; ident.pi_src = r.src;
    const key = lastState.freq_khz + ':' + r.pi;
    if (key === identKey) return;
    identKey = key;
    ident.tx = null;
    if (r.pi) lookupTx(lastState.freq_khz, r.pi, key);
}

// ---- internal plugins API (preferred) ---------------------------------------
let pluginsApi = null;
try {
    // plugins/hdradio_server.js  ->  server/plugins_api.js
    pluginsApi = require(path.join(__dirname, '..', 'server', 'plugins_api.js'));
} catch (e1) {
    try {
        pluginsApi = require(path.join(__dirname, '..', '..', 'server', 'plugins_api.js'));
    } catch (e2) {
        console.error(TAG, 'plugins_api not found – will try WebSocket client fallback');
    }
}

function buildMsg(value) {
    return JSON.stringify({
        type: 'hdradio',
        value: Object.assign({ from: 'server' }, value),
        source: 'server',
        target: BROADCAST,
    });
}

function wsSend(value) {
    const msg = buildMsg(value);
    // Preferred path: broadcast directly on the server's pluginsWss
    if (pluginsApi && typeof pluginsApi.getPluginsWss === 'function') {
        const wss = pluginsApi.getPluginsWss();
        if (wss && wss.clients) {
            wss.clients.forEach((client) => {
                if (client.readyState === 1) {
                    try { client.send(msg); } catch (e) { /* drop */ }
                }
            });
            return;
        }
    }
    // Fallback: old client WebSocket (may get 403 on newer webservers)
    if (pluginWs && pluginWs.readyState === 1) {
        try { pluginWs.send(msg); } catch (e) { /* drop */ }
    }
}

// Logo for the HD light. Read on each hello, so replacing the file only needs a page refresh.
function sendMark() {
    let b64 = '';
    for (const file of MARK_FILES) {
        try { b64 = fs.readFileSync(file).toString('base64'); break; } catch (e) { /* try the next; none: text fallback */ }
    }
    if (b64.length > 500000) { console.error(TAG, 'hd-logo.png is too large (keep it under 350 KB)'); b64 = ''; }
    console.log(TAG, b64 ? 'HD logo sent' : 'HD logo not found, looked for: ' + MARK_FILES.join(' and '));
    wsSend({ kind: 'mark', b64: b64 });
}

function broadcastArts() {
    for (const kind of ['logo', 'track', 'traffic', 'radar']) {
        const art = lastArts[kind];
        if (art) wsSend({ kind: 'art', asset_kind: kind, id: art.id, mime: art.mime, b64: art.b64 });
        else wsSend({ kind: 'art', asset_kind: kind, id: '' });
    }
}

function broadcastStatus() {
    wsSend({
        kind: 'status',
        online: hdOnline,
        readOnly: !cfg.allowControl,
        gainReadOnly: !cfg.allowControl || !cfg.allowGainControl,
        state: lastState,
        ident: ident,
        analog: { online: analog.online, mode: analog.mode, db: analog.db, last: analog.last, gains: analog.gains },
    });
}

// Listen for browser → plugin messages via the internal WSS
function attachPluginsWssListener() {
    if (!pluginsApi || typeof pluginsApi.getPluginsWss !== 'function') return false;
    const wss = pluginsApi.getPluginsWss();
    if (!wss) return false;

    // Hook every existing and future client so we see "hello" / "command" messages
    const onMessage = (data) => {
        let msg;
        try { msg = JSON.parse(data.toString()); } catch (e) { return; }
        if (!msg || msg.type !== 'hdradio' || !msg.value || msg.value.from !== 'client') return;
        handleClient(msg.value);
    };

    const hookClient = (ws) => {
        ws.on('message', onMessage);
    };
    wss.clients.forEach(hookClient);
    wss.on('connection', hookClient);

    console.log(TAG, 'using internal pluginsWss (no client WebSocket needed)');
    broadcastStatus();
    return true;
}

// Fallback client WebSocket (only used if plugins_api is unavailable)
let pluginWs = null;
let WebSocket;
try { WebSocket = require('ws'); } catch (e) { WebSocket = null; }

function connectPluginWsFallback() {
    if (!WebSocket) {
        console.error(TAG, 'no plugins_api and no "ws" module – cannot talk to browsers');
        return;
    }
    const main = findMainConfig();
    const port = (main.webserver && main.webserver.webserverPort) || 8080;
    const url = 'ws://127.0.0.1:' + port + '/data_plugins';
    console.log(TAG, 'fallback: connecting client WebSocket to', url);
    const ws = new WebSocket(url);
    pluginWs = ws;
    ws.on('open', () => {
        console.log(TAG, 'plugin websocket connected (fallback)');
        broadcastStatus();
        broadcastArts();
    });
    ws.on('message', (data) => {
        let msg;
        try { msg = JSON.parse(data.toString()); } catch (e) { return; }
        if (!msg || msg.type !== 'hdradio' || !msg.value || msg.value.from !== 'client') return;
        handleClient(msg.value);
    });
    ws.on('error', (err) => {
        console.error(TAG, 'plugin websocket error:', err && err.message ? err.message : err);
    });
    ws.on('close', () => {
        pluginWs = null;
        setTimeout(connectPluginWsFallback, 3000);
    });
}

// ---------------------------------------------------------------- commands from browsers
let lastCmdAt = 0;

function intInRange(v, lo, hi) {
    return Number.isInteger(v) && v >= lo && v <= hi ? v : undefined;
}

function handleClient(v) {
    if (v.kind === 'hello') { broadcastStatus(); broadcastArts(); sendMark(); return; }
    if (v.kind !== 'command') return;
    if (!cfg.allowControl) return;
    const now = Date.now();
    if (now - lastCmdAt < 150) return;
    lastCmdAt = now;

    let out = null;
    switch (v.cmd) {
        case 'enable': {
            out = { cmd: 'enable' };
            const khz = intInRange(Math.round(Number(v.khz)), 64000, 110000);
            const prog = intInRange(v.program, 0, 3);
            if (khz !== undefined) out.khz = khz;
            if (prog !== undefined) out.program = prog;
            break;
        }
        case 'disable':
            out = { cmd: 'disable' };
            break;
        case 'program': {
            const n = intInRange(v.n, 0, 3);
            if (n !== undefined) out = { cmd: 'program', n: n };
            break;
        }
        case 'audio_mode':
            if (['auto', 'digital', 'analog'].includes(v.mode)) out = { cmd: 'audio_mode', mode: v.mode };
            break;
        case 'gain': {
            if (!cfg.allowGainControl) break;
            if (v.mode === 'auto') {
                out = { cmd: 'gain', mode: 'auto' };
            } else if (v.mode === 'manual') {
                out = { cmd: 'gain', mode: 'manual' };
                const db = Number(v.db);
                if (v.db !== undefined && Number.isFinite(db) && db >= 0 && db <= 60) {
                    out.db = Math.round(db * 10) / 10;
                }
            }
            break;
        }
        case 'analog_gain': {
            if (!cfg.allowGainControl || !analog.online) break;
            if (lastState && lastState.enabled) break;
            if (v.mode === 'auto') {
                xdrdSend('gauto');
            } else if (v.mode === 'manual') {
                const db = Number(v.db);
                if (v.db !== undefined && Number.isFinite(db) && db >= 0 && db <= 60) {
                    xdrdSend('g' + (Math.round(db * 10) / 10).toFixed(1));
                } else {
                    xdrdSend('gmanual');
                }
            }
            break;
        }
        case 'tune': {
            const khz = intInRange(Math.round(Number(v.khz)), 64000, 110000);
            if (khz !== undefined) out = { cmd: 'tune', khz: khz };
            break;
        }
    }
    if (out) tcpSend(out);
}

// ---------------------------------------------------------------- xdrd link (analog gain)
function xdrdSend(line) {
    if (xdrd && !xdrd.destroyed && analog.online) xdrd.write(line + '\n');
}

function parseGainLine(line) {
    const parts = line.slice(1).split(',');
    const mode = parts[0] === 'manual' ? 'manual' : 'auto';
    const cur = Number(parts[1]);
    const last = Number(parts[2]);
    const gains = parts.slice(3).map(Number).filter((n) => Number.isFinite(n) && n >= 0 && n <= 60).slice(0, 64);
    return {
        online: true,
        mode: mode,
        db: Number.isFinite(cur) && cur >= 0 ? cur : null,
        last: Number.isFinite(last) && last >= 0 ? last : null,
        gains: gains,
    };
}

function connectXdrd() {
    if (!cfg.xdrdPort) return;
    let buf = '';
    let stage = 'salt';
    let failedAuth = false;
    const sock = net.createConnection({ host: cfg.xdrdHost, port: cfg.xdrdPort });
    xdrd = sock;
    sock.setNoDelay(true);
    sock.on('data', (chunk) => {
        buf += chunk.toString('utf8');
        let i;
        while ((i = buf.indexOf('\n')) >= 0) {
            const line = buf.slice(0, i).trim();
            buf = buf.slice(i + 1);
            if (stage === 'salt') {
                stage = 'ready';
                const hash = crypto.createHash('sha1').update(line + cfg.xdrdPassword).digest('hex');
                sock.write(hash + '\n');
                sock.write('g\n');
            } else if (line === 'a0') {
                failedAuth = true;
                console.error(TAG, 'rtl_xdrd rejected the password; set xdrdPassword in ' + CONFIG_FILE);
            } else if (line[0] === 'g' && line.length > 1) {
                analog = parseGainLine(line);
                broadcastStatus();
            }
        }
        if (buf.length > 4096) sock.destroy();
    });
    let handled = false;
    const down = () => {
        if (handled) return;
        handled = true;
        if (analog.online) {
            analog = { online: false, mode: 'auto', db: null, last: null, gains: [] };
            broadcastStatus();
        }
        sock.destroy();
        setTimeout(connectXdrd, failedAuth ? 30000 : 3000);
    };
    sock.on('error', down);
    sock.on('close', down);
}

// ---------------------------------------------------------------- TCP link to hd_server.py
function tcpSend(obj) {
    if (tcp && !tcp.destroyed) tcp.write(JSON.stringify(obj) + '\n');
}

function connectHd() {
    let buf = '';
    const sock = net.createConnection({ host: cfg.hdServerHost, port: cfg.hdServerPort });
    tcp = sock;
    sock.setNoDelay(true);
    sock.on('connect', () => {
        console.log(TAG, 'connected to hd_server at ' + cfg.hdServerHost + ':' + cfg.hdServerPort);
        hdOnline = true;
        broadcastStatus();
    });
    sock.on('data', (chunk) => {
        buf += chunk.toString('utf8');
        let i;
        while ((i = buf.indexOf('\n')) >= 0) {
            const line = buf.slice(0, i);
            buf = buf.slice(i + 1);
            try {
                const m = JSON.parse(line);
                if (m && m.type === 'status') {
                    lastState = m.state;
                    refreshIdent();
                    broadcastStatus();
                } else if (m && m.type === 'art') {
                    const kind = ['logo', 'track', 'traffic', 'radar'].includes(m.asset_kind) ? m.asset_kind : null;
                    const okId = typeof m.id === 'string' && m.id.length <= 32;
                    const okImg = typeof m.b64 === 'string' && m.b64.length <= 500000 &&
                                  (m.mime === 'image/jpeg' || m.mime === 'image/png');
                    if (kind) {
                        if (okId && okImg) lastArts[kind] = { id: m.id, mime: m.mime, b64: m.b64 };
                        else delete lastArts[kind];
                        wsSend({
                            kind: 'art',
                            asset_kind: kind,
                            id: (lastArts[kind] || {}).id || '',
                            mime: (lastArts[kind] || {}).mime,
                            b64: (lastArts[kind] || {}).b64,
                        });
                    }
                }
            } catch (e) { /* ignore malformed line */ }
        }
        if (buf.length > MAX_HD_LINE) sock.destroy();
    });
    const down = () => {
        if (hdOnline) {
            hdOnline = false;
            lastArts = {};
            ident = { pi: '', pi_src: '', tx: null }; identKey = '';
            broadcastStatus();
            broadcastArts();
        }
        sock.destroy();
        setTimeout(connectHd, 3000);
    };
    let handled = false;
    sock.on('error', () => { if (!handled) { handled = true; down(); } });
    sock.on('close', () => { if (!handled) { handled = true; down(); } });
}

// ---- boot -------------------------------------------------------------------
// plugins_api may not be registered yet when this file is first required.
// Retry a few times, then fall back to the client WebSocket.
(function startBridge() {
    let tries = 0;
    function attempt() {
        tries++;
        if (attachPluginsWssListener()) {
            connectHd();
            connectXdrd();
            console.log(TAG, 'server half started (internal pluginsWss <-> hd ' + cfg.hdServerHost + ':' + cfg.hdServerPort + ')');
            return;
        }
        if (tries < 20) {
            setTimeout(attempt, 500);
            return;
        }
        console.error(TAG, 'pluginsWss not available after retries – using WebSocket client fallback');
        connectPluginWsFallback();
        connectHd();
        connectXdrd();
        console.log(TAG, 'server half started (fallback ws <-> hd ' + cfg.hdServerHost + ':' + cfg.hdServerPort + ')');
    }
    attempt();
})();
