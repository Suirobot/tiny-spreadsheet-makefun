// Tiny spreadsheet evaluator: implements the make.fun formula subset (refs/ranges, arithmetic,
// comparison, IF/SUM/AVERAGE/MIN/MAX/COUNT/VLOOKUP/INDEX/MATCH/CONCAT/LEFT/RIGHT/LEN/DATE/YEAR/
// MONTH/DAY, Excel serials, stated coercions and errors, #CIRC! on reference cycles).
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input', O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const E = (e) => ({ e }), IE = (v) => v !== null && typeof v === 'object';
const TOK = /\s*(?:(\d+(?:\.\d+)?)|("(?:[^"]|"")*")|(\$?[A-Z]\$?[1-9]\d{0,2}(?::\$?[A-Z]\$?[1-9]\d{0,2})?)(?![A-Za-z0-9_.(])|([A-Za-z_][A-Za-z0-9_.]*)|(<>|<=|>=|[-+*/^&=<>%(),]))/y;
const CR = (s) => [s.charCodeAt(0) - 64, +s.slice(1)], FL = Math.floor;
function parse(src) {
  const ts = []; let m; TOK.lastIndex = 0;
  while (TOK.lastIndex < src.length && (m = TOK.exec(src)))
    ts.push(m[1] !== undefined ? ['n', +m[1]] : m[2] !== undefined ? ['s', m[2].slice(1, -1).replaceAll('""', '"')] : m[3] !== undefined ? ['r', m[3].replaceAll('$', '')] : m[4] !== undefined ? ['w', m[4].toUpperCase()] : ['o', m[5]]);
  let i = 0; const op = (v) => ts[i]?.[0] === 'o' && ts[i][1] === v;
  const bin = (nx, os) => () => { let a = nx(); while (ts[i]?.[0] === 'o' && os.includes(ts[i][1])) a = ['b', ts[i++][1], a, nx()]; return a; };
  function prim() {
    const t = ts[i++];
    if (t[0] === 'n' || t[0] === 's') return ['l', t[1]];
    if (t[0] === 'r') { const [p, q] = t[1].split(':'); if (!q) { const [c, r] = CR(p); return ['c', c, r]; } const a = CR(p), b = CR(q); return ['g', Math.min(a[0], b[0]), Math.min(a[1], b[1]), Math.max(a[0], b[0]), Math.max(a[1], b[1])]; }
    if (t[0] === 'w') { if (op('(')) { i++; const as = []; if (!op(')')) { as.push(cmp()); while (op(',')) { i++; as.push(cmp()); } } i++; return ['f', t[1], as]; } return t[1] === 'TRUE' || t[1] === 'FALSE' ? ['l', t[1] === 'TRUE'] : ['#', t[1]]; }
    const e = cmp(); i++; return e;
  }
  const un = () => (op('-') || op('+') ? ['u', ts[i++][1], un()] : prim());
  const pct = () => { let a = un(); while (op('%')) { i++; a = ['%', a]; } return a; };
  const cmp = bin(bin(bin(bin(bin(pct, ['^']), ['*', '/']), ['+', '-']), ['&']), ['=', '<>', '<', '>', '<=', '>=']);
  return cmp();
}
const DF = (y, m, d) => { y -= m <= 2 ? 1 : 0; const e = FL(y / 400), o = y - e * 400; return e * 146097 + o * 365 + FL(o / 4) - FL(o / 100) + FL((153 * (m + (m > 2 ? -3 : 9)) + 2) / 5) + d - 1 - 719468; };
const EP = DF(1899, 12, 30);
const CV = (z) => { z += 719468; const e = FL(z / 146097), d = z - e * 146097, o = FL((d - FL(d / 1460) + FL(d / 36524) - FL(d / 146096)) / 365), y = d - (365 * o + FL(o / 4) - FL(o / 100)), p = FL((5 * y + 2) / 153), m = p + (p < 10 ? 3 : -9); return [o + e * 400 + (m <= 2 ? 1 : 0), m, y - FL((153 * p + 2) / 5) + 1]; };
function book(text) {
  const M = new Map(), ord = [];
  for (const ln of text.split('\n')) { if (!ln) continue; const t = ln.indexOf('\t'), ref = ln.slice(0, t), s = ln.slice(t + 1), [c, r] = CR(ref), x = { c, r }; if (s[0] === '=') { x.a = parse(s.slice(1)); ord.push(ref); } else x.v = s[0] === "'" ? s.slice(1) : s === 'TRUE' ? true : s === 'FALSE' ? false : /^-?\d+(\.\d+)?$/.test(s) ? +s : s; M.set(r * 32 + c, x); }
  // static cycle detection (Tarjan) over formula cells named directly or via ranges
  const F = [...M.values()].filter((x) => x.a), dep = new Map();
  const walk = (n, S, R) => { if (n[0] === 'c') S.push(n); else if (n[0] === 'g') R.push(n); else if (n[0] === 'b') { walk(n[2], S, R); walk(n[3], S, R); } else if (n[0] === 'u' || n[0] === '%') walk(n[n.length - 1], S, R); else if (n[0] === 'f') n[2].forEach((a) => walk(a, S, R)); };
  for (const f of F) { const S = [], R = [], out = new Set(); walk(f.a, S, R); for (const s of S) { const g = M.get(s[2] * 32 + s[1]); if (g?.a) out.add(g); } for (const q of R) for (const g of F) if (g.c >= q[1] && g.c <= q[3] && g.r >= q[2] && g.r <= q[4]) out.add(g); dep.set(f, [...out]); }
  const circ = new Set(); { let n = 0; const ix = new Map(), lo = new Map(), st = [], on = new Set(); const vis = (v) => { ix.set(v, n); lo.set(v, n); n++; st.push(v); on.add(v); for (const w of dep.get(v)) { if (!ix.has(w)) { vis(w); lo.set(v, Math.min(lo.get(v), lo.get(w))); } else if (on.has(w)) lo.set(v, Math.min(lo.get(v), ix.get(w))); } if (lo.get(v) === ix.get(v)) { const cp = []; let w; do { w = st.pop(); on.delete(w); cp.push(w); } while (w !== v); if (cp.length > 1 || dep.get(v).includes(v)) cp.forEach((x) => circ.add(x)); } }; for (const f of F) if (!ix.has(f)) vis(f); }
  const fin = (x) => (Number.isFinite(x) ? x : E('#NUM!'));
  const get = (c, r) => { const x = M.get(r * 32 + c); if (!x) return null; if (!x.a) return x.v; if (circ.has(x)) return E('#CIRC!'); if (x.v === undefined) { const v = ev(x.a); x.v = v === null ? 0 : v === undefined ? E('#VALUE!') : v; } return x.v; };
  const TN = (v) => { if (typeof v === 'number' || v === null || IE(v)) return v === null ? 0 : v; if (typeof v === 'boolean') return v ? 1 : 0; const m = /^\s*([+-]?(?:\d+(?:\.\d*)?|\.\d+)(?:[eE][+-]?\d+)?)\s*(%?)\s*$/.exec(v); return m ? (m[2] ? +m[1] / 100 : +m[1]) : E('#VALUE!'); };
  const TT = (v) => typeof v === 'string' ? v : v === null ? '' : IE(v) ? v : typeof v === 'boolean' ? (v ? 'TRUE' : 'FALSE') : v === 0 ? '0' : String(Number(v.toPrecision(15)));
  const TB = (v) => { if (typeof v === 'boolean' || IE(v)) return v; if (v === null) return false; if (typeof v === 'number') return v !== 0; const u = v.toUpperCase(); return u === 'TRUE' ? true : u === 'FALSE' ? false : E('#VALUE!'); };
  const rk = (v) => (typeof v === 'number' ? 0 : typeof v === 'string' ? 1 : 2);
  const ord2 = (a, b) => { if (a === null || b === null) { if (a === null && b === null) return 0; if (a === null) a = typeof b === 'number' ? 0 : typeof b === 'string' ? '' : false; else b = typeof a === 'number' ? 0 : typeof a === 'string' ? '' : false; } const x = rk(a), y = rk(b); if (x !== y) return x < y ? -1 : 1; if (x === 1) { const p = a.toLowerCase(), q = b.toLowerCase(); return p < q ? -1 : p > q ? 1 : 0; } const p = Number(a), q = Number(b); return p < q ? -1 : p > q ? 1 : 0; };
  const rect = (n) => (n[0] === 'g' ? n : n[0] === 'c' ? ['g', n[1], n[2], n[1], n[2]] : null);
  const cells = (q) => { const o = []; for (let r = q[2]; r <= q[4]; r++) for (let c = q[1]; c <= q[3]; c++) o.push(get(c, r)); return o; };
  const nums = (as) => { const o = []; for (const a of as) { const q = rect(a); if (q) { for (const v of cells(q)) { if (IE(v)) return v; if (typeof v === 'number') o.push(v); } } else { const v = TN(ev(a)); if (IE(v)) return v; o.push(v); } } return o; };
  const look = (v, l, t) => { let f = -1; for (let k = 0; k < l.length; k++) { const x = l[k]; if (x === null || IE(x) || rk(x) !== rk(v)) continue; const o = ord2(x, v); if (t === 0) { if (o === 0) return k; } else if (t === 1 ? o <= 0 : o >= 0) f = k; else break; } return f; };
  const wh = (v) => (IE(v) ? v : Math.trunc(v)), cnt = (as, a, b) => as.length >= a && as.length <= b;
  const sum = (xs) => { let s = 0; for (const x of xs) s += x; return s; };
  const side = (as, l) => { if (!cnt(as, 1, 2)) return E('#VALUE!'); const t = TT(ev(as[0])); if (IE(t)) return t; const n = as.length === 2 ? wh(TN(ev(as[1]))) : 1; if (IE(n)) return n; if (n < 0) return E('#VALUE!'); return l ? t.slice(0, n) : n === 0 ? '' : t.slice(-n); };
  const part = (as, k) => { if (!cnt(as, 1, 1)) return E('#VALUE!'); let n = TN(ev(as[0])); if (IE(n)) return n; n = FL(n); return n < 61 || n > 2958465 ? E('#NUM!') : CV(n + EP)[k]; };
  const FN = {
    SUM: (as) => { const x = nums(as); return IE(x) ? x : fin(sum(x)); },
    AVERAGE: (as) => { const x = nums(as); return IE(x) ? x : x.length ? fin(sum(x) / x.length) : E('#DIV/0!'); },
    MIN: (as) => { const x = nums(as); return IE(x) ? x : x.reduce((m, v) => Math.min(m, v), x.length ? x[0] : 0); },
    MAX: (as) => { const x = nums(as); return IE(x) ? x : x.reduce((m, v) => Math.max(m, v), x.length ? x[0] : 0); },
    COUNT: (as) => { let n = 0; for (const a of as) { const q = rect(a); if (q) { for (const v of cells(q)) if (typeof v === 'number') n++; } else { const v = ev(a); if (typeof v === 'number' || typeof v === 'boolean' || (typeof v === 'string' && !IE(TN(v)))) n++; } } return n; },
    IF: (as) => { if (!cnt(as, 2, 3)) return E('#VALUE!'); const c = TB(ev(as[0])); return IE(c) ? c : c ? ev(as[1]) : as.length === 3 ? ev(as[2]) : false; },
    VLOOKUP: (as) => { if (!cnt(as, 3, 4)) return E('#VALUE!'); const v = ev(as[0]); if (IE(v)) return v; if (v === null) return E('#N/A'); const q = rect(as[1]); if (!q) return E('#VALUE!'); const col = wh(TN(ev(as[2]))); if (IE(col)) return col; const ap = as.length === 4 ? TB(ev(as[3])) : true; if (IE(ap)) return ap; if (col < 1) return E('#VALUE!'); if (col > q[3] - q[1] + 1) return E('#REF!'); const k = look(v, cells(['g', q[1], q[2], q[1], q[4]]), ap ? 1 : 0); return k < 0 ? E('#N/A') : get(q[1] + col - 1, q[2] + k); },
    INDEX: (as) => { if (!cnt(as, 2, 3)) return E('#VALUE!'); const q = rect(as[0]); if (!q) return E('#VALUE!'); let rw = wh(TN(ev(as[1]))); if (IE(rw)) return rw; let cl = 1; if (as.length === 3) { cl = wh(TN(ev(as[2]))); if (IE(cl)) return cl; } else if (q[2] === q[4] && q[3] > q[1]) { cl = rw; rw = 1; } if (rw < 1 || cl < 1) return E('#VALUE!'); return rw > q[4] - q[2] + 1 || cl > q[3] - q[1] + 1 ? E('#REF!') : get(q[1] + cl - 1, q[2] + rw - 1); },
    MATCH: (as) => { if (!cnt(as, 2, 3)) return E('#VALUE!'); const v = ev(as[0]); if (IE(v)) return v; if (v === null) return E('#N/A'); const q = rect(as[1]); if (!q) return E('#VALUE!'); let t = 1; if (as.length === 3) { t = wh(TN(ev(as[2]))); if (IE(t)) return t; t = Math.sign(t); } if (q[2] !== q[4] && q[1] !== q[3]) return E('#N/A'); const k = look(v, cells(q), t); return k < 0 ? E('#N/A') : k + 1; },
    CONCAT: (as) => { let s = ''; for (const a of as) { const q = rect(a); for (const v of q ? cells(q) : [ev(a)]) { const t = TT(v); if (IE(t)) return t; s += t; } } return s; },
    LEFT: (as) => side(as, 1), RIGHT: (as) => side(as, 0),
    LEN: (as) => { if (!cnt(as, 1, 1)) return E('#VALUE!'); const t = TT(ev(as[0])); return IE(t) ? t : t.length; },
    DATE: (as) => { if (!cnt(as, 3, 3)) return E('#VALUE!'); const p = []; for (const a of as) { const x = wh(TN(ev(a))); if (IE(x)) return x; p.push(x); } if (p[0] < 1900 || p[0] > 9999) return E('#NUM!'); const ms = p[0] * 12 + p[1] - 1, yy = FL(ms / 12), s = DF(yy, ms - yy * 12 + 1, 1) + p[2] - 1 - EP; return s < 61 || s > 2958465 ? E('#NUM!') : s; },
    YEAR: (as) => part(as, 0), MONTH: (as) => part(as, 1), DAY: (as) => part(as, 2),
  };
  function ev(n) {
    if (n[0] === 'l') return n[1];
    if (n[0] === 'c') return get(n[1], n[2]);
    if (n[0] === 'g') return E('#VALUE!');
    if (n[0] === '#') return E('#NAME?');
    if (n[0] === 'u') { const v = ev(n[2]); if (n[1] === '+') return v; const x = TN(v); return IE(x) ? x : x === 0 ? 0 : -x; }
    if (n[0] === '%') { const x = TN(ev(n[1])); return IE(x) ? x : x / 100; }
    if (n[0] === 'f') return Object.hasOwn(FN, n[1]) ? FN[n[1]](n[2]) : E('#NAME?');
    const op = n[1], a = ev(n[2]);
    if (op === '&') { const s = TT(a); if (IE(s)) return s; const t = TT(ev(n[3])); return IE(t) ? t : s + t; }
    const b = ev(n[3]);
    if ('=<>'.includes(op[0]) || op === '<>') { if (IE(a)) return a; if (IE(b)) return b; const o = ord2(a, b); return op === '=' ? o === 0 : op === '<>' ? o !== 0 : op === '<' ? o < 0 : op === '>' ? o > 0 : op === '<=' ? o <= 0 : o >= 0; }
    const x = TN(a); if (IE(x)) return x; const y = TN(b); if (IE(y)) return y;
    if (op === '+') return fin(x + y); if (op === '-') return fin(x - y); if (op === '*') return fin(x * y);
    if (op === '/') return y === 0 ? E('#DIV/0!') : fin(x / y);
    if (x === 0 && y === 0) return E('#NUM!'); if (x === 0 && y < 0) return E('#DIV/0!');
    const p = Math.pow(x, y); return Number.isNaN(p) ? E('#NUM!') : fin(p);
  }
  const fmt = (v) => (IE(v) ? v.e : typeof v === 'boolean' ? (v ? 'TRUE' : 'FALSE') : typeof v === 'string' ? JSON.stringify(v) : v === null ? '0' : String(v === 0 ? 0 : v));
  return ord.map((ref) => { const [c, r] = CR(ref); return `${ref}\t${fmt(get(c, r))}\n`; }).join('');
}
for (const id of readdirSync(I).sort()) { mkdirSync(join(O, id), { recursive: true }); writeFileSync(join(O, id, 'values.txt'), book(readFileSync(join(I, id, 'workbook.txt'), 'utf8'))); }
