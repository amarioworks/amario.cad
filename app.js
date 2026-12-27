/* Amario Millwork CAD: prototype. Plain script, no build step.
   Sections: units, document, scene/views, picking/snaps, command engine, commands,
   cabinet generator, panels, Python scripting, export, boot. */
(() => {
'use strict';
var edWin = null; // the script editor's own browser window, when it has one
const edOn = () => !!(edWin && !edWin.closed);
const $ = s => document.querySelector(s) || (edOn() ? edWin.document.querySelector(s) : null);
const $$ = s => [...document.querySelectorAll(s), ...(edOn() ? edWin.document.querySelectorAll(s) : [])];
const V = (x = 0, y = 0, z = 0) => new THREE.Vector3(x, y, z);
const T = a => new THREE.Vector3(a[0], a[1], a[2] || 0);
const r6 = n => Math.round(n * 1e6) / 1e6;
const A = v => [r6(v.x), r6(v.y), r6(v.z)];
const esc = s => String(s).replace(/[&<>"']/g, c => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' }[c]));

/* ---------- units ---------- */
function parseLen(s) {
  s = String(s).trim().toLowerCase(); if (!s) return NaN;
  let mm = false; if (s.endsWith('mm')) { mm = true; s = s.slice(0, -2).trim(); }
  s = s.replace(/"|in$/g, '').trim();
  let sign = 1; if (s[0] === '-') { sign = -1; s = s.slice(1).trim(); }
  let ft = 0; const fi = s.indexOf("'");
  if (fi >= 0) { ft = parseFloat(s.slice(0, fi)); if (isNaN(ft)) return NaN; s = s.slice(fi + 1).trim(); if (!s) return sign * ft * 12; }
  let m, v;
  if ((m = s.match(/^(\d+(?:\.\d+)?)[\s-]+(\d+)\/(\d+)$/))) v = +m[1] + m[2] / m[3];
  else if ((m = s.match(/^(\d+)\/(\d+)$/))) v = m[1] / m[2];
  else if (/^(\d+\.?\d*|\.\d+)$/.test(s)) v = parseFloat(s);
  else return NaN;
  if (mm) v /= 25.4;
  return sign * (ft * 12 + v);
}
function fmt(n) {
  if (!isFinite(n)) return '?'; if (curSt) return fmtStyle(n, curSt);
  const den = st.opt && st.opt.prec != null ? +st.opt.prec : 32; if (!den) return r6(Math.round(n * 1000) / 1000) + '"';
  const x = n * den; if (Math.abs(x - Math.round(x)) > 1e-3) return r6(Math.round(n * 1000) / 1000) + '"';
  const sign = n < -1e-9 ? '-' : ''; n = Math.abs(n);
  let w = Math.floor(n + 1e-9), f = Math.round((n - w) * den); if (f === den) { w++; f = 0; }
  if (!f) return sign + w + '"';
  let d = den; while (f % 2 === 0) { f /= 2; d /= 2; }
  return sign + (w ? w + ' ' : '') + f + '/' + d + '"';
}

/* ---------- document ---------- */
let doc, hist = [], hi = -1;
const sel = new Set();
const st = { gridSnap: true, snapStep: 0.25, ortho: false, osnap: true, snaps: { Origin: true, Point: true, End: true, Mid: true, Cen: true, Quad: true, Int: true, Perp: true, Tan: false, Near: false }, display: 'shaded', lastH: 0.75, lastOff: 1, lastCmd: null };
function newDoc() {
  return { v: 1, units: 'in', dimH: 1.25, current: 'Default', nextId: 1, groups: {}, objects: [],
    layers: [{ name: 'Default', color: '#000000', visible: true }, { name: 'M_PLYWOOD', color: '#FFE38F', visible: true },
      { name: 'IO_HARDWARE', color: '#00FFFF', visible: true }, { name: 'Dimensions', color: '#8a2be2', visible: true }] };
}
const byId = id => doc.objects.find(o => o.id === id);
const layerOf = o => doc.layers.find(l => l.name === o.layer) || doc.layers[0];
function ensureLayer(name, color) {
  let l = doc.layers.find(l => l.name === name);
  if (!l) { l = { name, color: color || '#000000', visible: true }; doc.layers.push(l); }
  else if (color) l.color = color;
  return l;
}
function addObj(o) { o.id = 'o' + (doc.nextId++); if (!o.layer) o.layer = doc.current; if (o.type === 'dim' && !o.style) o.style = curStyle().id; doc.objects.push(o); buildVisual(o); dirty = true; newIds.push(o.id); return o; }
function removeObj(id) { const i = doc.objects.findIndex(o => o.id === id); if (i < 0) return; doc.objects.splice(i, 1); dropVisual(id); sel.delete(id); dirty = true; }
function touch(o) { buildVisual(o); dirty = true; if (!histBusy) histUpdate(o.id, 0); }
let dirty = false;
function commit() {
  if (!dirty) return; dirty = false; histAny = doc.objects.some(o => o.hist);
  for (const g of Object.keys(doc.groups)) if (!doc.objects.some(o => o.group === g)) delete doc.groups[g];
  hist = hist.slice(0, hi + 1); hist.push(JSON.stringify(doc)); if (hist.length > 60) hist.shift(); hi = hist.length - 1;
  save(); refreshPanels(); draw();
}
function restore(json) { doc = JSON.parse(json); histAny = doc.objects.some(o => o.hist); sel.clear(); if (st.face) { st.face = null; showFace(null); } rebuildAll(); save(); refreshPanels(); }
function save() { try { localStorage.setItem('amario-cad-doc', serialize(2.5e6)); } catch (e) {} }

/* ---------- geometry helpers ---------- */
function newell(p) { const n = V(); for (let i = 0; i < p.length; i++) { const a = p[i], b = p[(i + 1) % p.length]; n.x += (a.y - b.y) * (a.z + b.z); n.y += (a.z - b.z) * (a.x + b.x); n.z += (a.x - b.x) * (a.y + b.y); } return n.normalize(); }
function arcPts(o) {
  const c = T(o.c), u = T(o.u), v = T(o.v), full = o.type === 'circle';
  const a0 = full ? 0 : o.a0, a1 = full ? Math.PI * 2 : o.a1, n = Math.max(6, Math.ceil(64 * (a1 - a0) / (Math.PI * 2)));
  const pts = []; for (let i = 0; i < (full ? n : n + 1); i++) { const a = a0 + (a1 - a0) * i / n; pts.push(c.clone().addScaledVector(u, Math.cos(a)).addScaledVector(v, Math.sin(a))); }
  return pts;
}
function dimGeomRaw(o) {
  if (o.kind) return dimKind(o);
  const a = T(o.a), b = T(o.b), off = T(o.off), d = T(o.d).normalize(), n = T(o.n).normalize(), e = n.clone().cross(d).normalize();
  const a2 = a.clone().addScaledVector(e, off.clone().sub(a).dot(e)), b2 = b.clone().addScaledVector(e, off.clone().sub(b).dot(e));
  const len = Math.abs(b2.clone().sub(a2).dot(d)), h = doc.dimH, sg = Math.sign(off.clone().sub(a).dot(e)) || 1;
  const ext = e.clone().multiplyScalar(sg * h * 0.4), tk = d.clone().add(e).normalize().multiplyScalar(h * 0.35);
  const lines = [{ pts: [a, a2.clone().add(ext)] }, { pts: [b, b2.clone().add(ext)] }, { pts: [a2, b2] },
    ...dimEnd(a2, d, e, h, tk), ...dimEnd(b2, d.clone().negate(), e, h, tk)];
  const mid = a2.clone().add(b2).multiplyScalar(0.5).addScaledVector(e, h * 0.75);
  return { lines, len, text: fmt(len), mid, x: d, y: e, n };
}
/* ---------- annotation styles: every dimension keeps its style; the current one is used for new dimensions ---------- */
var curSt = null;
const STY_UNITS = [['frac', 'Inches, fractions'], ['dec', 'Inches, decimal'], ['ftin', 'Feet and inches, fractions'], ['ftdec', 'Feet, decimal'], ['mm', 'Millimeters']], STY_ARROWS = [['Tick', 'Tick'], ['Arrow', 'Arrow'], ['Dot', 'Dot']];
function styles() { if (!doc.styles || !doc.styles.length) { const h = doc.dimH || 1.25, a = (doc.dimStyle && doc.dimStyle.arrow) || 'Tick'; doc.styles = [['s1', 'Inch Fractional', 'frac', 32], ['s2', 'Inch Decimal', 'dec', 3], ['s3', 'Foot-Inch Architectural', 'ftin', 16], ['s4', 'Feet Decimal', 'ftdec', 2], ['s5', 'Millimeters', 'mm', 1]].map(([id, name, units, prec]) => ({ id, name, units, prec, h, arrow: a })); doc.style = 's1'; } return doc.styles; }
const styleById = id => styles().find(s => s.id === id), curStyle = () => styleById(doc.style) || styles()[0];
function setDimH(h) { doc.dimH = h; curStyle().h = h; }
function fmtFrac(n, den) { const x = n * den; if (Math.abs(x - Math.round(x)) > 1e-3) return String(r6(Math.round(n * 1000) / 1000)); let w = Math.floor(n + 1e-9), f = Math.round((n - w) * den); if (f === den) { w++; f = 0; } if (!f) return String(w); let d = den; while (f % 2 === 0) { f /= 2; d /= 2; } return (w ? w + ' ' : '') + f + '/' + d; }
function fmtStyle(n, s) { const sg = n < -1e-9 ? '-' : '', a = Math.abs(n), p = Math.max(0, Math.min(6, s.prec | 0)); if (s.units === 'dec') return sg + a.toFixed(p) + '"'; if (s.units === 'ftdec') return sg + (a / 12).toFixed(p) + "'"; if (s.units === 'mm') return sg + (a * 25.4).toFixed(p) + ' mm';
  if (s.units === 'ftin') { let ft = Math.floor(a / 12 + 1e-9), r = Math.max(0, a - ft * 12); if (12 - r < 1e-3) { ft++; r = 0; } return sg + (ft ? ft + "'-" : '') + fmtFrac(r, s.prec || 16) + '"'; } return sg + fmtFrac(a, s.prec || 32) + '"'; }
function dimGeom(o) { const s = styleById(o.style) || curStyle(), h0 = doc.dimH, c0 = curSt; doc.dimH = s.h; curSt = s; try { const G = dimGeomRaw(o); G.h = s.h; return G; } finally { doc.dimH = h0; curSt = c0; } }
const tcache = new Map();
function tess(o) {
  let t = tcache.get(o.id); if (t) return t;
  const L = [], ends = [], mids = [], cens = [], quads = [];
  const segMids = (pts, closed) => { for (let i = 0; i < pts.length - (closed ? 0 : 1); i++) mids.push(pts[i].clone().add(pts[(i + 1) % pts.length]).multiplyScalar(0.5)); };
  if (o.type === 'point') ends.push(T(o.p));
  else if (o.type === 'polyline') { const p = o.pts.map(T); L.push({ pts: p, closed: o.closed }); ends.push(...p); segMids(p, o.closed); }
  else if (o.type === 'circle' || o.type === 'arc') {
    const p = arcPts(o); L.push({ pts: p, closed: o.type === 'circle' }); cens.push(T(o.c));
    if (o.type === 'arc') { ends.push(p[0], p[p.length - 1]); mids.push(p[p.length >> 1]); }
    else for (let k = 0; k < 4; k++) quads.push(p[Math.round(k * p.length / 4) % p.length]);
  } else if (o.type === 'extrusion') {
    const b = o.pts.map(T), d = T(o.dir), tp = b.map(p => p.clone().add(d));
    L.push({ pts: b, closed: true }, { pts: tp, closed: true });
    if (!o.smooth) { b.forEach((p, i) => { L.push({ pts: [p, tp[i]] }); mids.push(p.clone().add(tp[i]).multiplyScalar(0.5)); }); ends.push(...b, ...tp); segMids(b, true); segMids(tp, true); }
    else { const c = b.reduce((s, p) => s.add(p), V()).multiplyScalar(1 / b.length); cens.push(c, c.clone().add(d)); }
  } else if (o.type === 'dim') L.push(...dimGeom(o).lines);
  t = { L, ends, mids, cens, quads };
  if (o.type === 'spline') { const sp = splinePts(o); L.push({ pts: sp, closed: false }); ends.push(sp[0], sp[sp.length - 1]); }
  if (o.type === 'cloud') cloudTess(o, t);
  if (o.type === 'mesh') meshTess(o, t); else if (o.type === 'text') { L.push({ pts: textGeom(o).rect, closed: true }); ends.push(T(o.p)); t.noLine = true; }
  tcache.set(o.id, t); return t;
}
function xform(o, M) {
  const p = a => A(T(a).applyMatrix4(M)), z = V().applyMatrix4(M), vec = a => A(T(a).applyMatrix4(M).sub(z));
  if (o.type === 'point') o.p = p(o.p);
  else if (o.type === 'polyline') o.pts = o.pts.map(p);
  else if (o.type === 'circle' || o.type === 'arc') { o.c = p(o.c); o.u = vec(o.u); o.v = vec(o.v); }
  else if (o.type === 'extrusion') { o.pts = o.pts.map(p); o.dir = vec(o.dir); }
  else if (o.type === 'dim') { o.a = p(o.a); o.b = p(o.b); o.off = p(o.off); if (o.c) o.c = p(o.c); if (o.pts) o.pts = o.pts.map(p); o.d = A(T(vec(o.d)).normalize()); o.n = A(T(vec(o.n)).normalize()); }
  else if (o.type === 'mesh' || o.type === 'cloud') o.m = new THREE.Matrix4().fromArray(o.m || IDM).premultiply(M).toArray();
  else if (o.type === 'spline') o.pts = o.pts.map(p);
  else if (o.type === 'text') { o.p = p(o.p); const x = T(vec(o.x)), y = T(vec(o.y)); o.h = r6(o.h * y.length()); o.x = A(x.normalize()); o.y = A(y.normalize()); }
}
function xformIds(ids, M) {
  const set = new Set(ids), inv = new THREE.Matrix4().copy(M).invert(); histBusy = true;
  try { ids.forEach(id => { const o = byId(id); if (o) { xform(o, M); touch(o); } }); } finally { histBusy = false; }
  for (const [g, G] of Object.entries(doc.groups)) { const hit = (G.m || G.at) && doc.objects.some(o => o.group === g && set.has(o.id)); if (hit && G.at) G.at = A(T(G.at).applyMatrix4(M)); if (hit && G.m) G.m = new THREE.Matrix4().fromArray(G.m).premultiply(M).toArray().map(r6); }
  if (st.gumAt && ids.length && ids.every(id => sel.has(id))) st.gumAt.applyMatrix4(M);
  ids.forEach(id => { const o = byId(id); if (!o || !o.hist) return; if (o.hist.kind === 'xform') { const m = new THREE.Matrix4().fromArray(o.hist.m); o.hist.m = (set.has(o.hist.src) ? new THREE.Matrix4().copy(M).multiply(m).multiply(inv) : new THREE.Matrix4().copy(M).multiply(m)).toArray(); } else if (!set.has(o.hist.src)) delete o.hist; });
  ids.forEach(id => histUpdate(id, 0, set));
}
function cloneIds(ids, M) {
  const gm = {}, out = [];
  ids.forEach(id => { const s = byId(id); if (!s) return; const o = JSON.parse(JSON.stringify(s));
    if (o.group) { if (!gm[o.group]) { const ng = 'g' + (doc.nextId++); doc.groups[ng] = JSON.parse(JSON.stringify(doc.groups[o.group] || {})); gm[o.group] = ng; } o.group = gm[o.group]; }
    addObj(o); out.push(o.id); });
  xformIds(out, M); if (st.history) { const srcs = ids.filter(byId); out.forEach((id, i) => { const o = byId(id); if (o && srcs[i]) { o.hist = { src: srcs[i], kind: 'xform', m: M.toArray() }; histAny = true; } }); }
  return out;
}
function bboxOf(ids) { const b = new THREE.Box3(); ids.forEach(id => { const o = byId(id); if (!o) return; const t = tess(o); if (t.bb) b.union(t.bb); t.L.forEach(l => l.pts.forEach(p => b.expandByPoint(p))); if (o.type === 'point') b.expandByPoint(T(o.p)); }); return b; }
function partDims(o) { // thickness, width, length of a part, any orientation
  if (o.type === 'mesh') return meshDims(o);
  const b = o.pts.map(T), n = newell(b); let u = V(1, 0, 0), best = 0;
  for (let i = 0; i < b.length; i++) { const e = b[(i + 1) % b.length].clone().sub(b[i]); if (e.length() > best) { best = e.length(); u = e.normalize(); } }
  const v = n.clone().cross(u); let u0 = 1e9, u1 = -1e9, v0 = 1e9, v1 = -1e9;
  b.forEach(p => { const a = p.dot(u), c = p.dot(v); u0 = Math.min(u0, a); u1 = Math.max(u1, a); v0 = Math.min(v0, c); v1 = Math.max(v1, c); });
  return [u1 - u0, v1 - v0, T(o.dir).length()].sort((a, b) => a - b);
}

/* ---------- scene ---------- */
const canvas = $('#gl'), viewsEl = $('#views');
let renderer; try { renderer = new THREE.WebGLRenderer({ canvas, antialias: true }); } catch (e) { window.cadFail('This browser has 3D graphics (WebGL) turned off or does not support it, so the drawing views cannot open. Turn on hardware acceleration in the browser settings, or try another browser.'); throw e; }
renderer.autoClear = false;
const scene = new THREE.Scene(), root = new THREE.Group(); scene.add(root);
scene.add(new THREE.HemisphereLight(0xffffff, 0x666666, 0.8));
const sun = new THREE.DirectionalLight(0xffffff, 0.55); sun.position.set(-0.6, -1, 1.6); scene.add(sun);
const isDark = () => { const b = bgFor(st.display || 'shaded'); if (!b) return false; const c = new THREE.Color(b); return 0.299 * c.r + 0.587 * c.g + 0.114 * c.b < 0.35; };
const cssv = n => getComputedStyle(document.documentElement).getPropertyValue(n).trim();
function dispColor(hex) { const c = new THREE.Color(hex); const lum = 0.299 * c.r + 0.587 * c.g + 0.114 * c.b; if (isDark() && lum < 0.2) return new THREE.Color('#e6e6e6'); return c; }

const CP = [{ x: V(1, 0, 0), y: V(0, 1, 0) }, { x: V(1, 0, 0), y: V(0, 0, 1) }, { x: V(0, 1, 0), y: V(0, 0, 1) }];
CP.forEach(c => c.n = c.x.clone().cross(c.y));
const grids = []; let gridDark = null;
function buildGrids() {
  grids.forEach(g => { scene.remove(g); g.geometry.dispose(); }); grids.length = 0;
  const dark = gridDark = isDark(), minor = new THREE.Color(dark ? '#4a4f57' : '#a3a3a3'), major = new THREE.Color(st.opt.colMajor || (dark ? '#5d636c' : '#868686'));
  const O = st.opt, step = Math.max(0.0625, +O.gridStep || 2), N = Math.min(400, Math.round((+O.gridExtent || 120) / step)), E = N * step, gc = O.gridColor ? new THREE.Color(O.gridColor) : null, mj = Math.max(1, O.gridMajor | 0);
  [CP[0]].forEach(cp => {
    const pos = [], col = [];
    const add = (a, b, c) => { pos.push(a.x, a.y, a.z, b.x, b.y, b.z); col.push(c.r, c.g, c.b, c.r, c.g, c.b); };
    for (let k = -N; k <= N; k++) { const i = k * step;
      if (k === 0) continue; const c = k % mj === 0 ? major : (gc || minor);
      add(cp.x.clone().multiplyScalar(i).addScaledVector(cp.y, -E), cp.x.clone().multiplyScalar(i).addScaledVector(cp.y, E), c);
      add(cp.y.clone().multiplyScalar(i).addScaledVector(cp.x, -E), cp.y.clone().multiplyScalar(i).addScaledVector(cp.x, E), c);
    }
    add(cp.x.clone().multiplyScalar(-E), V(), major); add(V(), cp.x.clone().multiplyScalar(E), O.showAxes === false ? major : new THREE.Color(colr('axX')));
    add(cp.y.clone().multiplyScalar(-E), V(), major); add(V(), cp.y.clone().multiplyScalar(E), O.showAxes === false ? major : new THREE.Color(colr('axY')));
    const g = new THREE.BufferGeometry(); g.setAttribute('position', new THREE.Float32BufferAttribute(pos, 3)); g.setAttribute('color', new THREE.Float32BufferAttribute(col, 3));
    const ls = new THREE.LineSegments(g, new THREE.LineBasicMaterial({ vertexColors: true, depthWrite: false })); ls.renderOrder = -1; scene.add(ls); grids.push(ls);
  });
}
const prevGeo = new THREE.BufferGeometry();
const prevLine = new THREE.LineSegments(prevGeo, new THREE.LineBasicMaterial({ color: 0xffffff, depthTest: false })); prevLine.renderOrder = 10; prevLine.frustumCulled = false; scene.add(prevLine);
function setPreview(lines) {
  const pos = []; (lines || []).forEach(l => { const p = l.pts || l; for (let i = 0; i < p.length - 1; i++) pos.push(p[i].x, p[i].y, p[i].z, p[i + 1].x, p[i + 1].y, p[i + 1].z); if (l.closed && p.length > 2) { const a = p[p.length - 1], b = p[0]; pos.push(a.x, a.y, a.z, b.x, b.y, b.z); } });
  prevGeo.setAttribute('position', new THREE.Float32BufferAttribute(pos, 3)); prevLine.material.color.set(st.opt.feedback || (isDark() ? 0xffffff : 0x111111)); draw();
}

/* visuals */
const vis = new Map();
function dropVisual(id) { const v = vis.get(id); if (v) { root.remove(v.g); v.g.traverse(c => { if (c.geometry) c.geometry.dispose(); if (c.material) { if (c.material.map) c.material.map.dispose(); c.material.dispose(); } }); vis.delete(id); } tcache.delete(id); }
function buildVisual(o) {
  dropVisual(o.id);
  const g = new THREE.Group(), v = { g }; g.userData.id = o.id;
  if (o.type === 'point') { const pg = new THREE.BufferGeometry(); pg.setAttribute('position', new THREE.Float32BufferAttribute(o.p, 3)); v.pt = new THREE.Points(pg, new THREE.PointsMaterial({ size: 6, sizeAttenuation: false })); g.add(v.pt); }
  const t = tess(o); let pos = [];
  if (o.type === 'cloud') { const pg = new THREE.BufferGeometry(); pg.setAttribute('position', new THREE.BufferAttribute(t.P, 3)); const cd = o.cdata && MESH.get(o.cdata); v.hasCol = !!(cd && cd.length === t.P.length); if (v.hasCol) pg.setAttribute('color', new THREE.BufferAttribute(cd, 3)); v.cloud = new THREE.Points(pg, new THREE.PointsMaterial({ size: +st.opt.cloudPt || 2, sizeAttenuation: false, vertexColors: v.hasCol })); g.add(v.cloud); }
  const ld = [], lt = !t.E && o.type !== 'extrusion' && o.type !== 'dim' ? LTYPES[layerOf(o).ltype] : null;
  if (t.E) pos = t.E; else if (!t.noLine) t.L.forEach(l => { const p = l.pts; let acc = 0; const seg = (a, b) => { pos.push(a.x, a.y, a.z, b.x, b.y, b.z); const n = acc + a.distanceTo(b); ld.push(acc, n); acc = n; }; for (let i = 0; i < p.length - 1; i++) seg(p[i], p[i + 1]); if (l.closed) seg(p[p.length - 1], p[0]); });
  if (pos.length) { const lg = new THREE.BufferGeometry(); lg.setAttribute('position', new THREE.Float32BufferAttribute(pos, 3)); if (lt) lg.setAttribute('lineDistance', new THREE.Float32BufferAttribute(ld, 1)); v.line = new THREE.LineSegments(lg, lt ? new THREE.LineDashedMaterial({ dashSize: lt[0], gapSize: lt[1] }) : new THREE.LineBasicMaterial()); g.add(v.line); }
  if (o.type === 'extrusion' || o.type === 'mesh') { try { const P = o.type === 'mesh' ? t.P : extrusionTris(o); if (P.length) { const mg = new THREE.BufferGeometry(); mg.setAttribute('position', new THREE.BufferAttribute(P, 3)); mg.computeVertexNormals();
    v.mesh = new THREE.Mesh(mg, new THREE.MeshLambertMaterial({ side: THREE.DoubleSide, polygonOffset: true, polygonOffsetFactor: 1, polygonOffsetUnits: 1 })); v.mesh.userData.id = o.id; g.add(v.mesh); } } catch (e) {} }
  if ((o.type === 'dim' && o.kind !== 'hatch') || o.type === 'text') { const G = o.type === 'dim' ? dimGeom(o) : textGeom(o); v.text = textMesh(o.type === 'dim' ? G.text : o.s, o.type === 'dim' ? G.h : o.h); v.text.matrix.makeBasis(G.x, G.y, G.n).setPosition(G.mid); g.add(v.text); }
  vis.set(o.id, v); root.add(g); paint(o.id);
}
function paint(id) {
  const o = byId(id), v = vis.get(id); if (!o || !v) return;
  const L = layerOf(o), s = sel.has(id), lc = isLocked(o) ? new THREE.Color(colr('lockColor')) : dispColor(o.color || L.color), yel = new THREE.Color(st.opt.selColor || cssv('--sel') || '#e0a800');
  v.g.visible = layVis(L) && !o.hidden;
  if (v.pt) v.pt.material.color.copy(s ? yel : lc);
  if (v.cloud) v.cloud.material.color.copy(s ? yel : v.hasCol ? new THREE.Color('#ffffff') : lc);
  if (v.text) v.text.material.color.copy(s ? yel : lc);
  if (v.line) v.line.material.color.copy(s ? yel : (v.mesh && st.display !== 'wireframe' ? new THREE.Color(isDark() ? '#0c0d0f' : '#1a1a1a') : lc));
  if (v.mesh) {
    const c = new THREE.Color(o.color || L.color), lum = 0.299 * c.r + 0.587 * c.g + 0.114 * c.b;
    v.mesh.material.color.copy(lum < 0.2 ? new THREE.Color('#c9ccd0') : c); v.mesh.material.emissive.set(s ? 0x554400 : 0);
    v.mesh.visible = st.display !== 'wireframe'; const gx = st.display === 'ghosted' || st.display === 'xray'; v.mesh.material.transparent = gx; v.mesh.material.opacity = st.display === 'xray' ? 0.16 : gx ? 0.35 : 1; v.mesh.material.depthWrite = !gx; if (st.display === 'technical') { v.mesh.material.color.set('#f1f1f1'); v.mesh.material.emissive.set(s ? 0x554400 : 0x7c7c7c); } if (v.line) v.line.visible = st.display !== 'rendered' || s; v.mesh.material.needsUpdate = true;
  }
}
function repaintAll() { doc.objects.forEach(o => paint(o.id)); draw(); }
function rebuildAll() { [...vis.keys()].forEach(dropVisual); tcache.clear(); doc.objects.forEach(buildVisual); draw(); }

/* ---------- views ---------- */
const views = [
  { name: 'Top', ortho: true, dir: V(0, 0, 1), up: V(0, 1, 0), cp: CP[0], grid: 0 },
  { name: 'Perspective', ortho: false, cp: CP[0], grid: 0, th: -1.02, ph: 0.42, dist: 150 },
  { name: 'Front', ortho: true, dir: V(0, -1, 0), up: V(0, 0, 1), cp: CP[1], grid: 1 },
  { name: 'Right', ortho: true, dir: V(1, 0, 0), up: V(0, 0, 1), cp: CP[2], grid: 2 }];
views.forEach((v, i) => { v.el = $(`.pane[data-i="${i}"]`); v.target = V(15, -10, 15); v.size = 80; v.w = v.h = 100;
  v.cam = v.ortho ? new THREE.OrthographicCamera(-1, 1, 1, -1, 0.1, 20000) : new THREE.PerspectiveCamera(32, 1, 0.5, 20000); });
views.forEach(v => { v.camO = v.ortho ? v.cam : new THREE.OrthographicCamera(-1, 1, 1, -1, 0.1, 20000); v.camP = v.ortho ? new THREE.PerspectiveCamera(32, 1, 0.5, 20000) : v.cam; v.display = 'shaded'; if (v.th == null) { v.th = -1.02; v.ph = 0.42; v.dist = 150; } });
let av = views[1];
function updateCam(v) {
  if (!v.ortho && v.camO && v.camP) v.cam = v.par ? v.camO : v.camP;
  const c = v.cam, asp = v.w / v.h, flat = v.ortho || v.par, off = flat ? Math.max(5000, 3 * (v.ortho ? v.size : v.dist)) : 0;
  if (flat) { c.near = 0.1; c.far = off * 2 + 10000; } else { c.near = Math.max(0.0002, v.dist * 0.004); c.far = Math.max(20000, v.dist * 40); }
  if (!v.ortho && v.par) { const useV = v.dirv && st.opt.rotStyle === 'view', dir = useV ? v.dirv.clone() : V(Math.cos(v.ph) * Math.cos(v.th), Math.cos(v.ph) * Math.sin(v.th), Math.sin(v.ph)), size = 2 * v.dist * Math.tan(16 * Math.PI / 180); c.left = -size * asp / 2; c.right = size * asp / 2; c.top = size / 2; c.bottom = -size / 2; c.position.copy(v.target).addScaledVector(dir, off); if (useV) c.up.copy(v.upv); else c.up.set(0, 0, 1); c.lookAt(v.target); c.updateProjectionMatrix(); c.updateMatrixWorld(); return; }
  if (v.ortho) { c.left = -v.size * asp / 2; c.right = v.size * asp / 2; c.top = v.size / 2; c.bottom = -v.size / 2; c.position.copy(v.target).addScaledVector(v.dir, off); c.up.copy(v.up); }
  else if (v.dirv && st.opt.rotStyle === 'view') { c.aspect = asp; c.position.copy(v.target).addScaledVector(v.dirv, v.dist); c.up.copy(v.upv); }
  else { c.aspect = asp; c.position.set(Math.cos(v.ph) * Math.cos(v.th), Math.cos(v.ph) * Math.sin(v.th), Math.sin(v.ph)).multiplyScalar(v.dist).add(v.target); c.up.set(0, 0, 1); }
  c.lookAt(v.target); c.updateProjectionMatrix(); c.updateMatrixWorld();
}
let needs = false;
function draw() { if (!needs) { needs = true; requestAnimationFrame(render); } }
function render() {
  needs = false; const R = viewsEl.getBoundingClientRect(); if (R.width < 2 || R.height < 2) return;
  renderer.setScissorTest(false); renderer.setClearColor(cssv('--line') || '#888'); renderer.clear();
  renderer.setScissorTest(true);
  for (const v of views) {
    const r = v.el.getBoundingClientRect(); if (r.width < 2 || r.height < 2) continue;
    v.w = r.width; v.h = r.height; updateCam(v); if (st.display !== v.display) { st.display = v.display; doc.objects.forEach(o => paint(o.id)); if (gridDark !== isDark()) buildGrids(); } { const g = grids[0], q = v.cp; if (g) { g.visible = st.grid !== false; g.matrixAutoUpdate = false; g.matrix.makeBasis(q.x, q.y, q.n).setPosition(q.o || ZERO); g.matrixWorldNeedsUpdate = true; } } renderer.clippingPlanes = v.clip ? [v.clip] : NOCLIP;
    const x = r.left - R.left, y = R.bottom - r.bottom;
    renderer.setViewport(x, y, r.width, r.height); renderer.setScissor(x, y, r.width, r.height); renderer.setClearColor(bgFor(v.display) || cssv('--view') || '#bdbdbd'); renderer.clear(); renderer.render(scene, v.cam);
  }
  drawOverlay();
}
function resize() { const R = viewsEl.getBoundingClientRect(); renderer.setPixelRatio(Math.min(devicePixelRatio || 1, 2)); renderer.setSize(R.width, R.height, false); draw(); }
new ResizeObserver(resize).observe(viewsEl);
function setActive(v) { if (av === v) return; av = v; $('#dispsel').value = v.display || 'shaded'; views.forEach(x => x.el.classList.toggle('act', x === v)); if (uiReady) { syncViewTabs(); const f = document.activeElement; if (!sel.size && !(f && f.closest('#tab-props'))) refreshProps(); } }
function maximize(v, on) { viewsEl.classList.toggle('max', on); views.forEach(x => x.el.classList.toggle('maxed', on && x === v)); if (on) setActive(v); resize(); if (uiReady) { syncViewTabs(); if (!isPhone()) try { localStorage.setItem('amario-cad-viewmode', on ? '1' : '4'); } catch (e) {} } }
const isMax = () => viewsEl.classList.contains('max');
function zoomExtents(ids, box, only) {
  const b = box || bboxOf(ids || doc.objects.filter(shown).map(o => o.id)); if (b.isEmpty()) { b.set(V(-20, -20, 0), V(40, 20, 30)); }
  const c = b.getCenter(V()), s = b.getSize(V());
  (only ? [only] : views).forEach(v => { v.target.copy(c); if (v.ortho) { const right = v.up.clone().cross(v.dir); const h = Math.abs(s.dot(new THREE.Vector3(Math.abs(v.up.x), Math.abs(v.up.y), Math.abs(v.up.z)))), w = Math.abs(s.dot(new THREE.Vector3(Math.abs(right.x), Math.abs(right.y), Math.abs(right.z)))); v.size = Math.max(h, w / Math.max(0.2, v.w / v.h), 0.05) * 1.25; } else v.dist = Math.max(s.length(), 0.05) * 0.5 / Math.tan(16 * Math.PI / 180) * 1.15 / Math.min(1, v.w / v.h); });
  draw();
}

/* ---------- screen math, picking, snaps ---------- */
const rc = new THREE.Raycaster(), ZERO = new THREE.Vector3();
function toScreen(p, v) { const q = p.clone().project(v.cam); return { x: (q.x + 1) / 2 * v.w, y: (1 - q.y) / 2 * v.h, z: q.z }; }
function ray(v, x, y) { updateCam(v); rc.setFromCamera({ x: x / v.w * 2 - 1, y: -(y / v.h * 2 - 1) }, v.cam); return rc.ray; }
function planeHit(v, x, y, through) { const pl = new THREE.Plane().setFromNormalAndCoplanarPoint(v.cp.n, through || v.cp.o || ZERO); return ray(v, x, y).intersectPlane(pl, V()); }
function segD(px, py, a, b) { const dx = b.x - a.x, dy = b.y - a.y, l = dx * dx + dy * dy; let t = l ? ((px - a.x) * dx + (py - a.y) * dy) / l : 0; t = Math.max(0, Math.min(1, t)); return { d: Math.hypot(px - a.x - t * dx, py - a.y - t * dy), t }; }
const shown = o => layVis(layerOf(o)) && !o.hidden;
function eachSeg(o, v, fn) { const t = tess(o); for (const l of t.L) { const s = l.pts.map(p => toScreen(p, v)); const n = s.length - (l.closed ? 0 : 1); for (let i = 0; i < n; i++) { const j = (i + 1) % s.length; if (s[i].z > 1 || s[j].z > 1) continue; if (fn(s[i], s[j], l.pts[i], l.pts[j]) === false) return; } } }
function pickAll(v, x, y, tol) {
  updateCam(v); const found = new Map(), note = (id, d) => { if (!found.has(id) || found.get(id) > d) found.set(id, d); };
  // what is in front: in the solid display modes an edge or point hidden behind a nearer face cannot be picked through that face
  const solidView = !['wireframe', 'ghosted', 'xray'].includes(v.display); let hits = []; const R = ray(v, x, y), ro = R.origin.clone(), rd = R.direction.clone();
  if (v.display !== 'wireframe') { const ms = []; vis.forEach(z => { const o = byId(z.g.userData.id); if (z.mesh && z.g.visible && o && !isLocked(o)) ms.push(z.mesh); }); rc.intersectObjects(ms, false).forEach(h => { const id = h.object.userData.id; if (!hits.some(q => q.id === id)) hits.push({ id, d: h.distance }); }); }
  const hit = hits[0] || null, hidden = (o, p) => solidView && hit && o.id !== hit.id && p.clone().sub(ro).dot(rd) > hit.d + 0.05;
  for (const o of doc.objects) { if (!shown(o) || isLocked(o) || !passFilter(o)) continue;
    if (o.type === 'cloud') { const P = tess(o).P, stp = Math.max(1, Math.floor(P.length / 3 / 20000)) * 3, q = V(); for (let i = 0; i < P.length; i += stp) { const s = toScreen(q.set(P[i], P[i + 1], P[i + 2]), v), d = Math.hypot(s.x - x, s.y - y); if (s.z <= 1 && d < tol && !hidden(o, q)) note(o.id, d); } continue; }
    if (o.type === 'point') { const s = toScreen(T(o.p), v), d = Math.hypot(s.x - x, s.y - y); if (d < tol && !hidden(o, T(o.p))) note(o.id, d); continue; }
    eachSeg(o, v, (a, b, pa, pb) => { const r = segD(x, y, a, b); if (r.d < tol && !hidden(o, pa.clone().lerp(pb, r.t))) note(o.id, r.d); }); }
  const out = [...found.entries()].sort((p, q) => p[1] - q[1]).map(e => e[0]); (solidView ? hits.slice(0, 1) : hits).forEach(q => { if (!out.includes(q.id)) out.push(q.id); }); out.ed = found; out.hits = hits; return out;
}
function pickObject(v, x, y, tol) { return pickAll(v, x, y, tol)[0] || null; }
try { st.selMenu = localStorage.getItem('amario-cad-selmenu') !== '0'; } catch (e) { st.selMenu = true; }
// what a click could mean. A block, cabinet or group counts as one item, and only items that really overlap at that spot are listed
function pickUnits(v, x, y, tol, touch) { const all = pickAll(v, x, y, tol), ed = all.ed, hits = all.hits, solid = !['wireframe', 'ghosted', 'xray'].includes(v.display), unit = id => { const o = byId(id); return o.group || id; }, near = [...ed.entries()].sort((a, b) => a[1] - b[1]), front = hits[0];
  const edges = near.filter(([id, d]) => d <= near[0][1] + (touch ? 5 : 2.5)).filter(([id, d]) => !(solid && front && isSolid(byId(id)) && unit(id) !== unit(front.id) && d > tol * 0.45)).map(e => e[0]); let ids = edges.length ? edges : solid ? (front ? [front.id] : []) : hits.map(q => q.id);
  const seen = new Set(), out = []; const push = id => { const u = unit(id); if (!seen.has(u)) { seen.add(u); out.push(id); } }; ids.forEach(push);
  // in a flat view a countertop hides the cabinet it sits on: offer both when they touch and at least one is a block
  if (solid && v.ortho && out.length && hits.length > 1) { const mem = id => { const g = byId(id).group; return g ? doc.objects.filter(o => o.group === g).map(o => o.id) : [id]; }, box = id => bboxOf(mem(id)).expandByScalar(0.13), first = out.slice(), B = first.map(box); hits.forEach(q => { if (!seen.has(unit(q.id)) && first.some((id, i) => (byId(id).group || byId(q.id).group) && B[i].intersectsBox(box(q.id)))) push(q.id); }); }
  return out; }
function pickMenu(v, x, y, ids, apply) { const R = v.el.getBoundingClientRect(), cx = R.left + x, cy = R.top + y, label = o => (o.group ? ((doc.groups[o.group] || {}).name || 'Group') + '  ·  ' + ({ cabinet: 'cabinet', block: 'block' }[(doc.groups[o.group] || {}).kind] || 'group') : (o.name || ({ polyline: o.closed ? 'Closed curve' : 'Polyline', extrusion: 'Solid', mesh: o.part ? 'Solid' : 'Mesh', dim: 'Dimension', spline: 'Curve', cloud: 'Point cloud' })[o.type] || o.type[0].toUpperCase() + o.type.slice(1)) + '  ·  ' + o.layer);
  popup({ getBoundingClientRect: () => ({ left: cx, right: cx, top: cy, bottom: cy }) }, (add, sep) => { sep('Which one?'); ids.forEach(id => add(label(byId(id)), () => { setPreview([]); apply(id); })); add('None', () => setPreview([])); });
  [...vmenu.querySelectorAll('button')].slice(0, ids.length).forEach((bt, i) => { const show = () => { const o = byId(ids[i]); if (o) { setPreview((o.group ? doc.objects.filter(q => q.group === o.group) : [o]).flatMap(q => tess(q).L.map(l => ({ pts: l.pts, closed: !!l.closed })))); draw(); } }; bt.onmouseenter = show; bt.onfocus = show; }); }
function windowPick(v, x0, y0, x1, y1, crossing) {
  updateCam(v); const xa = Math.min(x0, x1), xb = Math.max(x0, x1), ya = Math.min(y0, y1), yb = Math.max(y0, y1), out = [];
  const inside = s => s.x >= xa && s.x <= xb && s.y >= ya && s.y <= yb;
  const cut = (a, b, c, d) => { const o = (p, q, r) => (q.x - p.x) * (r.y - p.y) - (q.y - p.y) * (r.x - p.x); return o(a, b, c) * o(a, b, d) < 0 && o(c, d, a) * o(c, d, b) < 0; };
  const R = [{ x: xa, y: ya }, { x: xb, y: ya }, { x: xb, y: yb }, { x: xa, y: yb }];
  for (const o of doc.objects) { if (!shown(o) || isLocked(o) || !passFilter(o)) continue; let all = true, any = false, n = 0;
    if (o.type === 'point') { const s = toScreen(T(o.p), v); all = any = inside(s); n = 1; }
    if (o.type === 'cloud') { const P = tess(o).P, stp = Math.max(1, Math.floor(P.length / 3 / 60000)) * 3, q = V(); for (let i = 0; i < P.length; i += stp) { n++; const c = toScreen(q.set(P[i], P[i + 1], P[i + 2]), v); if (c.z <= 1 && inside(c)) any = true; else all = false; if (any && !all) break; } }
    eachSeg(o, v, (a, b) => { n++; const ia = inside(a), ib = inside(b); if (!(ia && ib)) all = false; if (ia || ib || R.some((r, i) => cut(a, b, r, R[(i + 1) % 4]))) any = true; });
    if (n && (crossing ? any : all)) out.push(o.id); }
  // left to right: a cabinet, block or group counts only when all of it is inside the window
  if (!crossing) { const inn = new Set(out), bad = new Set(doc.objects.filter(o => o.group && shown(o) && !inn.has(o.id)).map(o => o.group)); return out.filter(id => !bad.has(byId(id).group)); }
  // right to left: a window drawn wholly on a face touches that solid too, even though it crosses none of its edges
  if (v.display !== 'wireframe') { const id = pickSolidAt(v, (xa + xb) / 2, (ya + yb) / 2); if (id && !out.includes(id) && passFilter(byId(id))) out.push(id); }
  return out;
}
function pickSolidAt(v, x, y) { ray(v, x, y); const ms = []; vis.forEach(z => { const o = byId(z.g.userData.id); if (z.mesh && z.g.visible && o && !isLocked(o)) ms.push(z.mesh); }); const q = rc.intersectObjects(ms, false)[0]; return q ? q.object.userData.id : null; }
function findSnap(v, x, y, skip) {
  const objs = skip ? doc.objects.filter(o => o.id !== skip) : doc.objects;
  if (!st.osnap) return null; let best = null, bd = 13;
  const test = (p, kind) => { const s = toScreen(p, v); if (s.z > 1) return; const d = Math.hypot(s.x - x, s.y - y); if (d < bd) { bd = d; best = { p: p.clone(), kind }; } };
  if (st.snaps.Origin) { const O = v.cp.o || ZERO; test(O, 'Origin'); if (O.lengthSq() > 1e-8) test(ZERO, 'World origin'); }
  objs.forEach(o => { if (o.type === 'cloud' && st.snaps.Point && shown(o) && tess(o).P.length / 3 > 20000) { const c = cloudNearest(o, v, x, y, bd); if (c && c.d < bd) { bd = c.d; best = { p: c.p, kind: 'Point' }; } } });
  for (const o of objs) { if (!shown(o)) continue; const t = tess(o);
    if (o.type === 'point' || o.type === 'cloud' ? st.snaps.Point : st.snaps.End) t.ends.forEach(p => test(p, o.type === 'point' || o.type === 'cloud' ? 'Point' : 'End'));
    if (st.snaps.Mid) t.mids.forEach(p => test(p, 'Mid'));
    if (st.snaps.Cen) t.cens.forEach(p => test(p, 'Cen'));
    if (st.snaps.Quad) t.quads.forEach(p => test(p, 'Quad')); }
  const base = req && req.base;
  if (st.snaps.Int || (st.snaps.Perp && base)) { const nearSegs = []; for (const o of objs) { if (!shown(o) || nearSegs.length > 60) continue; eachSeg(o, v, (a, b, A3, B3) => { if (segD(x, y, a, b).d < 22) nearSegs.push([A3, B3]); }); }
    if (st.snaps.Int) for (let i = 0; i < nearSegs.length; i++) for (let j = i + 1; j < nearSegs.length; j++) { const k = segX(nearSegs[i][0], nearSegs[i][1], nearSegs[j][0], nearSegs[j][1]); if (k != null && k > 1e-6 && k < 1 - 1e-6) test(nearSegs[i][0].clone().lerp(nearSegs[i][1], k), 'Int'); }
    if (st.snaps.Perp && base) nearSegs.forEach(([a, b]) => { const ab = b.clone().sub(a), k = base.clone().sub(a).dot(ab) / ab.lengthSq(); if (k >= 0 && k <= 1) { const f = a.clone().addScaledVector(ab, k); if (f.distanceTo(base) > 1e-6) test(f, 'Perp'); } }); }
  if (st.snaps.Tan && base) for (const o of objs) { if (!shown(o) || (o.type !== 'circle' && o.type !== 'arc')) continue; const c = T(o.c), u = T(o.u), w = T(o.v), r2 = u.lengthSq(), d = base.clone().sub(c), px = d.dot(u) / r2, py = d.dot(w) / r2, dist = Math.hypot(px, py); if (dist <= 1.0001) continue; const ph = Math.atan2(py, px), al = Math.acos(1 / dist); [ph + al, ph - al].forEach(a => test(c.clone().addScaledVector(u, Math.cos(a)).addScaledVector(w, Math.sin(a)), 'Tan')); }
  if (best || !st.snaps.Near) return best; bd = 10;
  for (const o of objs) { if (!shown(o)) continue; eachSeg(o, v, (a, b, A3, B3) => { const r = segD(x, y, a, b); if (r.d < bd) { bd = r.d; best = { p: A3.clone().lerp(B3, r.t), kind: 'Near' }; } }); }
  return best;
}
function pointAt(v, x, y) {
  const r = req && req.kind === 'point' ? req : null, s = r && !r.nosnap ? findSnap(v, x, y) : null; let p, raw = null, track = null;
  if (r && r.axis) { const o = r.axis.o, d = r.axis.d; let t; // a distance along a fixed direction (heights)
    if (s) t = s.p.clone().sub(o).dot(d); else { const ry = ray(v, x, y), w = o.clone().sub(ry.origin), b = d.dot(ry.direction), den = 1 - b * b; if (den < 1e-4) return null; t = (b * ry.direction.dot(w) - d.dot(w)) / den; if (st.gridSnap) t = Math.round(t / st.snapStep) * st.snapStep; }
    return { p: o.clone().addScaledVector(d, t), snap: s }; }
  if (s) { p = s.p; if (st.project) { const O = v.cp.o || ZERO; p = p.clone().addScaledVector(v.cp.n, -p.clone().sub(O).dot(v.cp.n)); } } else {
    p = planeHit(v, x, y, r && st.planar !== false ? r.base : null); if (!p) return null; raw = p.clone();
    if (st.gridSnap) { const q = st.snapStep, O = v.cp.o || ZERO, e = p.clone().sub(O); p = O.clone().addScaledVector(v.cp.x, Math.round(e.dot(v.cp.x) / q) * q).addScaledVector(v.cp.y, Math.round(e.dot(v.cp.y) / q) * q).addScaledVector(v.cp.n, e.dot(v.cp.n)); }
  }
  if (r && r.base) {
    if ((st.ortho !== shiftDown) && !s) { const d = p.clone().sub(r.base); let ax = v.cp.x, m = -1; [v.cp.x, v.cp.y, v.cp.n].forEach(a => { const k = Math.abs(d.dot(a)); if (k > m) { m = k; ax = a; } }); p = r.base.clone().addScaledVector(ax, d.dot(ax)); const len = d.dot(ax); if (Math.abs(len) > 1e-9) track = { kind: 'Ortho', dir: ax.clone().multiplyScalar(Math.sign(len)), len: Math.abs(len), deg: ax === v.cp.n ? null : ((Math.atan2(ax.dot(v.cp.y) * len, ax.dot(v.cp.x) * len) * 180 / Math.PI) + 360) % 360 }; }
    else if (st.polar && !s && raw) { // polar tracking: lock onto the nearest multiple of the polar angle when the cursor is close to it
      const d = raw.clone().sub(r.base), dx = d.dot(v.cp.x), dy = d.dot(v.cp.y), len = Math.hypot(dx, dy), inc = (+st.opt.polarAngle || 45) * Math.PI / 180, a = Math.atan2(dy, dx), k = Math.round(a / inc) * inc;
      if (len > 1e-9 && Math.abs(a - k) < 5 * Math.PI / 180) { let L = len * Math.cos(a - k); const q = +st.opt.polarDist > 0 ? +st.opt.polarDist : (st.gridSnap ? st.snapStep : 0); if (q) L = Math.round(L / q) * q; const dir = v.cp.x.clone().multiplyScalar(Math.cos(k)).addScaledVector(v.cp.y, Math.sin(k)); p = r.base.clone().addScaledVector(dir, L).addScaledVector(v.cp.n, d.dot(v.cp.n)); track = { kind: 'Polar', dir, len: L, deg: ((Math.round(k * 180 / Math.PI * 100) / 100) + 360) % 360 }; } }
    if (r.tab) { const d = p.clone().sub(r.base), k = d.dot(r.tab); p = r.base.clone().addScaledVector(r.tab, k); track = { kind: 'Locked', dir: r.tab.clone().multiplyScalar(k < 0 ? -1 : 1), len: Math.abs(k), deg: null }; }
    if (r.dist != null) { const d = p.clone().sub(r.base); if (d.length() > 1e-9) p = r.base.clone().addScaledVector(d.normalize(), r.dist); }
  }
  if (r && st.dyn && dynReq === req && (dynLock.a != null || dynLock.b != null)) p = dynApply(v, r, p);
  let tlines = null; if (r && st.smart && !s && raw && r.smartPts && r.smartPts.length && r.dist == null && !r.tab) { const sm = smartTrack(v, raw, r, track); if (sm) { p = sm.p; track = sm.track; tlines = sm.lines; } }
  if (track && r.dist != null) track.len = r.dist;
  return { p, snap: s, track, tlines };
}

/* ---------- command engine ---------- */
const histEl = $('#hist'), cmdEl = $('#cmd'), promptEl = $('#prompt'), optsEl = $('#opts'), acEl = $('#ac');
function log(s, err) { histAll.push(String(s)); if (histAll.length > 3000) histAll.shift(); if (sedRunning) sedOut(s, err); const d = document.createElement('div'); if (err) d.className = 'err'; d.textContent = s; histEl.appendChild(d); while (histEl.childNodes.length > 200) histEl.firstChild.remove(); histEl.scrollTop = histEl.scrollHeight; }
class Cancel extends Error {}
let req = null, running = null, uiReady = false;
function ask(r) { return new Promise((res, rej) => { req = Object.assign(r, { res, rej }); showPrompt(); if (macroQ.length) { const t = macroQ.shift(); setTimeout(() => { if (req === r) submit(/^_?enter$/i.test(t) ? '' : t); }, 0); } }); }
function answer(val) { const r = req; if (!r) return; req = null; setPreview([]); $('#snapm').style.display = 'none'; $('#tracktip').style.display = 'none'; if (typeof dynEl !== 'undefined' && dynEl) dynEl.style.display = 'none'; showPrompt(); if (val && r.lastP) val.lastP = r.lastP; r.res(val); }
function cancel() { hideAc(); macroQ = []; if (req) { const r = req; req = null; setPreview([]); $('#snapm').style.display = 'none'; $('#tracktip').style.display = 'none'; if (typeof dynEl !== 'undefined' && dynEl) dynEl.style.display = 'none'; r.rej(new Cancel()); } }
function showPrompt() {
  promptEl.textContent = req ? req.prompt + ':' : 'Command:'; promptEl.classList.toggle('idle', !req); if (typeof dynPrompt === 'function') setTimeout(dynPrompt, 0); optsEl.textContent = '';
  const mk = (t, fn, act) => { const b = document.createElement('button'); b.type = 'button'; b.textContent = t; if (act) b.className = 'act'; b.onclick = fn; optsEl.appendChild(b); };
  if (req) { (req.options || []).forEach(o => mk(o, () => answer({ opt: o })));
    if (req.kind === 'objects' || req.kind === 'number' || req.kind === 'string' || req.enter) mk(req.okLabel || (req.kind === 'number' ? 'OK ' + fmtDef(req) : 'Done'), () => submit(''), true);
    mk('Cancel', cancel, true); }
  cmdEl.placeholder = req ? '' : 'Type a command, e.g. Line, Box, Cabinet';
  if (uiReady) syncSelbar();
}
const fmtDef = r => r.angle ? r.def + '°' : r.plain ? String(r.def) : fmt(r.def);
const getPoint = (prompt, o = {}) => ask(Object.assign({ kind: 'point', prompt }, o));
async function needPoint(prompt, o) { const r = await getPoint(prompt, o); if (!r.pt) throw new Cancel(); return r.pt; }
async function getNumber(prompt, def, o = {}) { const r = await ask(Object.assign({ kind: 'number', prompt: `${prompt} <${o.angle ? def + '°' : o.plain ? def : fmt(def)}>`, def }, o)); return r.num; }
async function getObjects(prompt, filter) {
  if (!sel.size) { await ask({ kind: 'objects', prompt }); }
  let ids = [...sel]; if (filter) ids = ids.filter(id => filter(byId(id))); if (!ids.length) { log('Nothing suitable selected.'); throw new Cancel(); } return ids;
}
function parsePoint(txt, base) {
  let rel = false, s = txt.trim(); if (/^w-?[\d.]/i.test(s)) { const q = s.slice(1).split(',').map(parseLen); return q.length >= 2 && !q.some(n => n == null || isNaN(n)) ? V(q[0], q[1], q[2] || 0) : null; } if (/^[@r]/i.test(s)) { rel = true; s = s.slice(1).trim(); }
  const cp = av.cp, o = rel && base ? base : (cp.o ? cp.o.clone() : V()); let m;
  if ((m = s.match(/^(.+)<(.+)$/))) { const d = parseLen(m[1]), a = parseFloat(m[2]) * Math.PI / 180; if (isNaN(d) || isNaN(a)) return null; const b = base || o; return b.clone().addScaledVector(cp.x, d * Math.cos(a)).addScaledVector(cp.y, d * Math.sin(a)); }
  const parts = s.split(','); if (parts.length < 2 || parts.length > 3) return null; const n = parts.map(parseLen); if (n.some(isNaN)) return null;
  return o.clone().addScaledVector(cp.x, n[0]).addScaledVector(cp.y, n[1]).addScaledVector(cp.n, n[2] || 0);
}
function submit(txt) {
  txt = txt.trim(); hideAc();
  if (!req) { if (running) return; if (!txt) { if (st.lastCmd) run(st.lastCmd); return; } if (cmdHist[cmdHist.length - 1] !== txt) cmdHist.push(txt); cmdHi = -1;
    if (/^\d+$/.test(txt)) { if (!layerKey(txt)) log(`No layer has the shortcut ${txt}. Set one in the Layers panel.`, true); return; }
    const al = st.opt.aliases[txt.toUpperCase()]; if (al) txt = macroClean(al);
    const parts = txt.split(/\s+/); if (parts.length > 1 && resolveCmd(parts[0])) { macroQ = parts.slice(1); run(parts[0]).catch(() => {}); return; } run(txt); return; }
  if (req.kind !== 'string' && txt.toLowerCase() === 'sv') return swapShade();
  if (req.kind !== 'string' && QUICKV[txt.toLowerCase()]) return quickView(txt.toLowerCase());
  if (txt) log(req.prompt + ': ' + txt);
  if (req.kind === 'string') return txt ? answer({ str: txt }) : cancel();
  if (!txt) { if (req.kind === 'number') return answer({ num: req.def }); if (req.kind === 'objects' || req.enter) return answer({ enter: true }); return; }
  if (req.options && isNaN(parseLen(txt))) { const o = req.options.find(o => o.toLowerCase().startsWith(txt.replace(/^_/, '').toLowerCase())); if (o) return answer({ opt: o }); }
  if (req.kind === 'option') return log('Pick one of the options.');
  if (req.kind === 'number') { const n = req.angle || req.plain ? parseFloat(txt) : parseLen(txt); if (!isNaN(n)) return answer({ num: n }); return log('Type a number.', true); }
  if (req.kind === 'point') {
    const p = parsePoint(txt, req.base); if (p) return answer({ pt: p });
    const n = parseLen(txt); if (!isNaN(n)) { if (req.num) return answer({ num: n }); if (req.base) { req.dist = n; return log(`Distance locked at ${fmt(n)}. Click a direction.`); } }
    return log('Type a point as x,y or x,y,z (use @ for relative, or length<angle).', true);
  }
}
const CMD = {}, ALIAS = {};
function def(name, fn, aliases = []) { CMD[name.toLowerCase()] = { name, fn }; aliases.forEach(a => ALIAS[a.toLowerCase()] = name.toLowerCase()); }
async function run(name) {
  const key = resolveCmd(name); if (!key) return log(`Unknown command: ${name}`, true);
  if (req || running) { cancel(); await new Promise(r => setTimeout(r, 0)); }
  const c = CMD[key]; if (!c.quiet) st.lastCmd = key; running = key; log('Command: ' + c.name); markTool();
  newIds = []; if (st.face && key !== 'selface') { st.face = null; showFace(null); }
  try { await c.fn(); } catch (e) { if (e instanceof Cancel) log('Cancelled.'); else { log('Error: ' + e.message, true); console.error(e); } }
  hideSizes(); macroQ = []; if (newIds.length) lastIds = newIds;
  if (running === key) { running = null; req = null; setPreview([]); showPrompt(); markTool(); }
  commit(); draw();
}
function setSel(ids, mode) {
  if (st.face) { st.face = null; showFace(null); } st.gumAt = null;
  ids = ids.filter(id => { const o = byId(id); return o && (mode === 'remove' || !isLocked(o)); });
  const before = new Set(sel); if (!mode) sel.clear();
  ids.forEach(id => { const o = byId(id); const grp = o && o.group ? doc.objects.filter(x => x.group === o.group).map(x => x.id) : [id]; grp.forEach(g => mode === 'remove' ? sel.delete(g) : sel.add(g)); });
  new Set([...before, ...sel]).forEach(paint); refreshProps(); syncSelbar(); draw();
}

/* ---------- commands ---------- */
const cpx = () => av.cp;
function rectPts(a, b, cp) { const d = b.clone().sub(a), du = d.dot(cp.x), dv = d.dot(cp.y); return [a.clone(), a.clone().addScaledVector(cp.x, du), a.clone().addScaledVector(cp.x, du).addScaledVector(cp.y, dv), a.clone().addScaledVector(cp.y, dv)]; }
function circleObj(c, r, cp) { return { type: 'circle', c: A(c), u: A(cp.x.clone().multiplyScalar(r)), v: A(cp.y.clone().multiplyScalar(r)) }; }
function circlePrev(c, r, cp) { return { pts: arcPts({ type: 'circle', c: A(c), u: A(cp.x.clone().multiplyScalar(r)), v: A(cp.y.clone().multiplyScalar(r)) }), closed: true }; }
const selLines = ids => { const L = []; ids.forEach(id => { const o = byId(id); if (o && L.length < 400) L.push(...tess(o).L); }); return L; };
const moved = (L, M) => L.map(l => ({ pts: l.pts.map(p => p.clone().applyMatrix4(M)), closed: l.closed }));

def('Polyline', async () => {
  const pts = [];
  for (;;) { const r = await getPoint(pts.length ? 'Next point' : 'Start of polyline', { base: pts[pts.length - 1], enter: pts.length >= 2, options: pts.length >= 3 ? ['Close', 'Undo'] : pts.length ? ['Undo'] : [], preview: p => [pts.concat([p])] });
    if (r.pt) pts.push(r.pt); else if (r.opt === 'Undo') pts.pop(); else { if (pts.length >= 2) addObj({ type: 'polyline', pts: pts.map(A), closed: r.opt === 'Close' }); return; } }
}, ['pl']);
def('Arc', async () => {
  const cp = cpx(), c = await needPoint('Center of arc'), s = await needPoint('Start of arc', { base: c, preview: p => [[c, p]] });
  const u = s.clone().sub(c), v = cp.n.clone().cross(u), ang = p => { const d = p.clone().sub(c); let a = Math.atan2(d.dot(v), d.dot(u)); if (a <= 1e-9) a += Math.PI * 2; return a; };
  const mk = p => ({ type: 'arc', c: A(c), u: A(u), v: A(v), a0: 0, a1: ang(p) });
  const e = await needPoint('End of arc', { base: c, preview: p => [arcPts(mk(p))] }); addObj(mk(e));
}, ['a']);
def('Point', async () => { const p = await needPoint('Location of point'); addObj({ type: 'point', p: A(p) }); });
def('Move', async () => { const ids = await getObjects('Select objects to move'), L = selLines(ids); const a = await needPoint('Point to move from');
  const b = await needPoint('Point to move to', { base: a, preview: p => [[a, p], ...moved(L, new THREE.Matrix4().makeTranslation(p.x - a.x, p.y - a.y, p.z - a.z))] });
  xformIds(ids, new THREE.Matrix4().makeTranslation(b.x - a.x, b.y - a.y, b.z - a.z)); }, ['m']);
def('Copy', async () => { const ids = await getObjects('Select objects to copy'), L = selLines(ids); const a = await needPoint('Point to copy from'); let n = 0;
  for (;;) { const r = await getPoint('Point to copy to', { base: a, enter: n > 0, preview: p => [[a, p], ...moved(L, new THREE.Matrix4().makeTranslation(p.x - a.x, p.y - a.y, p.z - a.z))] }); if (!r.pt) return; const b = r.pt; cloneIds(ids, new THREE.Matrix4().makeTranslation(b.x - a.x, b.y - a.y, b.z - a.z)); n++; draw(); } }, ['co', 'cp']);
const rotM = (c, axis, deg) => new THREE.Matrix4().makeTranslation(c.x, c.y, c.z).multiply(new THREE.Matrix4().makeRotationAxis(axis, deg * Math.PI / 180)).multiply(new THREE.Matrix4().makeTranslation(-c.x, -c.y, -c.z));
function mirrorM(a, b, n) { const nn = b.clone().sub(a).cross(n).normalize(), d = nn.dot(a); const M = new THREE.Matrix4(); M.set(1 - 2 * nn.x * nn.x, -2 * nn.x * nn.y, -2 * nn.x * nn.z, 2 * d * nn.x, -2 * nn.y * nn.x, 1 - 2 * nn.y * nn.y, -2 * nn.y * nn.z, 2 * d * nn.y, -2 * nn.z * nn.x, -2 * nn.z * nn.y, 1 - 2 * nn.z * nn.z, 2 * d * nn.z, 0, 0, 0, 1); return M; }
def('Delete', async () => { const ids = await getObjects('Tap or click the objects to delete, then Done'); ids.forEach(removeObj); refreshProps(); log(`Deleted ${ids.length} object${ids.length > 1 ? 's' : ''}.`); }, ['del', 'erase']);
function offsetPolyline(o, dist, side, cpn) {
  const p = o.pts.map(T); let n = p.length > 2 ? newell(p) : cpn.clone(); if (n.lengthSq() < 0.5) n = cpn.clone();
  let bi = 0, bd = 1e9; const segs = p.length - (o.closed ? 0 : 1);
  for (let i = 0; i < segs; i++) { const a = p[i], b = p[(i + 1) % p.length], ab = b.clone().sub(a), t = Math.max(0, Math.min(1, side.clone().sub(a).dot(ab) / ab.lengthSq())), d = a.clone().addScaledVector(ab, t).distanceTo(side); if (d < bd) { bd = d; bi = i; } }
  const sd = Math.sign(side.clone().sub(p[bi]).dot(n.clone().cross(p[(bi + 1) % p.length].clone().sub(p[bi])))) || 1;
  const nrm = i => n.clone().cross(p[(i + 1) % p.length].clone().sub(p[i])).normalize().multiplyScalar(sd * dist);
  const out = [];
  for (let i = 0; i < p.length; i++) {
    const hasPrev = o.closed || i > 0, hasNext = o.closed || i < p.length - 1, ip = (i - 1 + p.length) % p.length;
    if (hasPrev && hasNext) { const n1 = nrm(ip), n2 = nrm(i), d1 = p[i].clone().sub(p[ip]).normalize(), d2 = p[(i + 1) % p.length].clone().sub(p[i]).normalize();
      const a = p[i].clone().add(n1), b = p[i].clone().add(n2), cr = d1.clone().cross(d2).dot(n);
      if (Math.abs(cr) < 1e-9) out.push(a); else { const t = b.clone().sub(a).cross(d2).dot(n) / cr; out.push(a.addScaledVector(d1, t)); } }
    else out.push(p[i].clone().add(nrm(hasNext ? i : ip)));
  }
  return { type: 'polyline', pts: out.map(A), closed: o.closed, layer: o.layer };
}
def('Offset', async () => {
  const ids = await getObjects('Select a curve to offset', o => o.type === 'polyline' || o.type === 'circle' || o.type === 'spline'); let o = byId(ids[0]); if (o.type === 'spline') o = Object.assign({}, o, { type: 'polyline', pts: tess(o).L[0].pts.map(A), closed: false });
  const d = await getNumber('Offset distance', st.lastOff); if (!d) throw new Cancel(); st.lastOff = d; const side = await needPoint('Side to offset');
  if (o.type === 'circle') { const c = T(o.c), r = T(o.u).length(), nr = side.distanceTo(c) > r ? r + d : r - d; if (nr <= 0) return log('Offset is larger than the radius.', true); const k = nr / r; addObj({ type: 'circle', c: o.c, u: A(T(o.u).multiplyScalar(k)), v: A(T(o.v).multiplyScalar(k)), layer: o.layer }); }
  else addObj(offsetPolyline(o, d, side, cpx().n)); setSel([]);
}, ['o']);
function makeDim(a, b, off, cp) { const lo = (p, ax) => p.dot(ax), r = ax => { const v = [lo(a, ax), lo(b, ax)].sort((x, y) => x - y), c = lo(off, ax); return c < v[0] ? v[0] - c : c > v[1] ? c - v[1] : 0; }; const horiz = r(cp.y) >= r(cp.x); return { type: 'dim', a: A(a), b: A(b), off: A(off), d: A(horiz ? cp.x : cp.y), n: A(cp.n) }; }
def('Dim', async () => { const cp = cpx(), a = await needPoint('First dimension point'), b = await needPoint('Second dimension point', { base: a, preview: p => [[a, p]] });
  const off = await needPoint('Dimension line location', { preview: p => dimGeom(makeDim(a, b, p, cp)).lines }); const o = makeDim(a, b, off, cp); ensureLayer('Dimensions', '#8a2be2'); o.layer = 'Dimensions'; addObj(o); log('Dimension: ' + dimGeom(o).text); }, ['d', 'dimension']);
def('Distance', async () => { const a = await needPoint('First point'), b = await needPoint('Second point', { base: a, preview: p => [[a, p]] }); const d = b.clone().sub(a); log(`Distance = ${fmt(a.distanceTo(b))}   dx ${fmt(d.x)}  dy ${fmt(d.y)}  dz ${fmt(d.z)}`); }, ['di']);
def('4View', async () => { maximize(av, !isMax()); }, ['maxviewport', 'mv']);
['Top', 'Perspective', 'Front', 'Right'].forEach((n, i) => def(n, async () => { maximize(views[i], true); }));
['Shaded', 'Wireframe', 'Ghosted'].forEach(n => def(n, async () => { st.display = n.toLowerCase(); $('#dispsel').value = st.display; repaintAll(); }));
def('Undo', async () => { if (hi > 0) { hi--; restore(hist[hi]); } else log('Nothing to undo.'); }, ['u']); CMD.undo.quiet = true;
def('Redo', async () => { if (hi < hist.length - 1) { hi++; restore(hist[hi]); } else log('Nothing to redo.'); }); CMD.redo.quiet = true;
def('SelAll', async () => setSel(doc.objects.filter(shown).map(o => o.id)));
def('SelNone', async () => setSel([]));
def('Ortho', async () => toggle('ortho')); def('Polar', async () => toggle('polar'), ['polartracking', 'polarsnap']); def('GridSnap', async () => toggle('gridSnap'), ['snap']); def('Osnap', async () => toggle('osnap'));
def('New', async () => { doc = newDoc(); docName = 'millwork-drawing'; docFile = null; sel.clear(); rebuildAll(); dirty = true; log('Started a new empty drawing. Undo brings the last one back.'); });
def('Layer', async () => openTab('layers'));
def('PartList', async () => openTab('parts'), ['cutlist', 'parts']);
def('Cabinet', async () => {
  const p = await cabinetDialog(lastCab, 'New cabinet'); lastCab = p;
  const b = new THREE.Box3(); Object.entries(doc.groups).forEach(([g, G]) => { if (G.kind === 'cabinet') b.union(bboxOf(doc.objects.filter(o => o.group === g).map(o => o.id))); });
  const next = b.isEmpty() ? V() : V(b.max.x, 0, 0);
  const r = await getPoint(`Back-left floor corner of cabinet (Done places it at x ${fmt(next.x)})`, { enter: true, preview: q => cabOutline(p, q) });
  const at = r.pt || next; const ids = makeCabinet(p, new THREE.Matrix4().makeTranslation(at.x, at.y, at.z)); setSel(ids); log(`${cabName(p)} placed: ${ids.length} parts.`); if (doc.objects.length === ids.length) zoomExtents();
}, ['cab']);

function toggle(k) { st[k] = !st[k]; if (k === 'ortho' && st.ortho) st.polar = false; if (k === 'polar' && st.polar) st.ortho = false; syncStatus(); log(`${k === 'gridSnap' ? 'Grid snap' : k === 'ortho' ? 'Ortho' : k === 'polar' ? 'Polar tracking' : 'Osnap'} ${st[k] ? 'on' : 'off'}.`); }

/* ---------- cabinet generator ---------- */
let lastCab = { type: 'base', W: 30, H: 34.5, D: 24, t: 0.75, bt: 0.25, dt: 0.75, tk: 4, tr: 3, shelves: 1, doors: 2, drawers: 3, joint: 'blind' };
const TYPE_DEF = { base: { H: 34.5, D: 24, shelves: 1 }, drawer: { H: 34.5, D: 24 }, wall: { H: 30, D: 13, shelves: 2 }, tall: { H: 84, D: 24, shelves: 4 } };
const cabName = p => `${{ base: 'Base', drawer: 'Drawer base', wall: 'Wall', tall: 'Tall' }[p.type]} cabinet ${fmt(p.W)} wide`;
function cabinetParts(p) {
  const { type, W, H, t, bt } = p, toe = type !== 'wall', k = toe ? p.tk : 0, fronts = type === 'drawer' ? p.drawers : p.doors, dt = fronts > 0 ? p.dt : 0, Db = p.D - dt;
  if (W <= 2 * t + 1 || Db <= bt + 2 || H <= k + 2 * t + 1) throw new Error('Cabinet is too small for these thicknesses.');
  const joint = p.joint || 'butt', jd = joint === 'butt' ? 0 : t / 2, bl = joint === 'blind' ? 0.5 : 0; // dado depth, blind setback from the front edge
  const P = [], box = (name, x, y, z, dx, dy, dz) => P.push({ name, pts: [[x, y, z], [x + dx, y, z], [x + dx, y + dy, z], [x, y + dy, z]], dir: [0, 0, dz] });
  // a panel housed in both sides: tongues of depth jd run into the sides; with a blind dado the tongue stops short of the front edge
  const housed = (name, y0, y1, z, th, front) => { const a = t, b = W - t; if (!jd) return box(name, a, y0, z, b - a, y1 - y0, th); const yt = y0 + (front ? bl : 0);
    P.push({ name, cuts: true, dir: [0, 0, th], pts: yt > y0 ? [[a, y0, z], [b, y0, z], [b, yt, z], [b + jd, yt, z], [b + jd, y1, z], [a - jd, y1, z], [a - jd, yt, z], [a, yt, z]] : [[a - jd, y0, z], [b + jd, y0, z], [b + jd, y1, z], [a - jd, y1, z]] }); };
  const sidePts = x => toe ? [[x, 0, 0], [x, -(Db - p.tr), 0], [x, -(Db - p.tr), k], [x, -Db, k], [x, -Db, H], [x, 0, H]] : [[x, 0, 0], [x, -Db, 0], [x, -Db, H], [x, 0, H]];
  P.push({ name: 'Left side', side: true, pts: sidePts(0), dir: [t, 0, 0] }, { name: 'Right side', side: true, pts: sidePts(W - t), dir: [t, 0, 0] });
  const iw = W - 2 * t, id = Db - bt;
  housed('Bottom', -Db, -bt, k, t, true);
  if (type === 'base' || type === 'drawer') { housed('Front stretcher', -Db, -Db + 4, H - t, t, true); housed('Back stretcher', -bt - 4, -bt, H - t, t, false); } else housed('Top', -Db, -bt, H - t, t, true);
  if (jd) P.push({ name: 'Back', cuts: true, pts: [[t - jd, -bt, k], [W - t + jd, -bt, k], [W - t + jd, 0, k], [t - jd, 0, k]], dir: [0, 0, H - k] }); else box('Back', t, -bt, k, iw, bt, H - k);
  if (toe) box('Toe kick', t, -(Db - p.tr), 0, iw, t, k);
  if (type !== 'drawer') { const zb = k + t, zt = H - t; for (let i = 1; i <= p.shelves; i++) box('Adjustable shelf', t + 0.0625, -(Db - 0.5), zb + i * (zt - zb) / (p.shelves + 1) - t / 2, iw - 0.125, id - 0.5, t); }
  const rv = 0.0625, gap = 0.125, z0 = k + rv, fh = H - k - 2 * rv, fw = W - 2 * rv;
  if (type !== 'drawer' && p.doors > 0) { const w = (fw - (p.doors - 1) * gap) / p.doors; for (let i = 0; i < p.doors; i++) box(p.doors === 2 ? (i ? 'Right door' : 'Left door') : 'Door', rv + i * (w + gap), -Db - dt, z0, w, dt, fh); }
  if (type === 'drawer') { const n = p.drawers, h = (fh - (n - 1) * gap) / n; for (let i = 0; i < n; i++) box('Drawer front', rv, -Db - dt, z0 + i * (h + gap), fw, dt, h); }
  return P;
}
let warnedButt = false;
function makeCabinet(p, M, gid) {
  let parts = cabinetParts(p); gid = gid || 'g' + (doc.nextId++);
  if (parts.some(q => q.cuts)) {
    if (!K) { parts = cabinetParts(Object.assign({}, p, { joint: 'butt' })); if (!warnedButt) { warnedButt = true; log('The solid kernel is not loaded, so this cabinet was built with butt joints. Edit the cabinet to cut the joinery once it loads.', true); } }
    else { const ex = q => toMan({ type: 'extrusion', pts: q.pts, dir: q.dir }), cm = parts.filter(q => q.cuts).map(ex), u = K.Manifold.union(cm);
      try { parts.filter(q => q.side).forEach(q => { const s = ex(q), r = K.Manifold.difference([s, u]); q.data = putMesh(fromMan(r)); s.delete(); r.delete(); }); } finally { cm.forEach(m => m.delete()); u.delete(); } }
  }
  doc.groups[gid] = { kind: 'cabinet', name: cabName(p), params: Object.assign({}, p), m: M.toArray().map(r6) }; ensureLayer('M_PLYWOOD', null);
  return parts.map(q => { const o = q.data ? { type: 'mesh', data: q.data, part: true } : { type: 'extrusion', pts: q.pts, dir: q.dir }; Object.assign(o, { name: q.name, layer: 'M_PLYWOOD', group: gid }); xform(o, M); return addObj(o).id; });
}
function cabOutline(p, at) { const b = [V(0, 0, 0), V(p.W, 0, 0), V(p.W, -p.D, 0), V(0, -p.D, 0)].map(q => q.add(at)), t = b.map(q => q.clone().add(V(0, 0, p.H))); return [{ pts: b, closed: true }, { pts: t, closed: true }, ...b.map((q, i) => [q, t[i]])]; }
async function cabinetDialog(p0, title) {
  await ensureKernel().catch(() => null);
  return new Promise((res, rej) => {
    const d = $('#cabdlg'), f = id => $('#c-' + id); let p = Object.assign({}, p0);
    const fill = () => { ['W', 'H', 'D', 't', 'bt', 'dt', 'tk', 'tr'].forEach(k => f(k).value = fmt(p[k]).replace('"', '')); f('joint').value = p.joint || 'butt'; f('shelves').value = p.shelves; f('doors').value = p.doors; f('drawers').value = p.drawers; f('type').value = p.type; rows(); };
    const rows = () => { const t = f('type').value; $('#r-tk').hidden = $('#r-tr').hidden = t === 'wall'; $('#r-sh').hidden = $('#r-do').hidden = t === 'drawer'; $('#r-dr').hidden = t !== 'drawer'; };
    f('type').onchange = () => { const t = f('type').value; Object.assign(p, TYPE_DEF[t], { type: t }); fill(); };
    $('#cabtitle').textContent = title; $('#caberr').textContent = ''; fill();
    const done = ok => { d.close(); $('#cabform').onsubmit = null; ok ? res(p) : rej(new Cancel()); };
    $('#cabcancel').onclick = () => done(false); d.oncancel = e => { e.preventDefault(); done(false); };
    $('#cabform').onsubmit = e => { e.preventDefault(); const q = { type: f('type').value, joint: f('joint').value };
      for (const k of ['W', 'H', 'D', 't', 'bt', 'dt', 'tk', 'tr']) { q[k] = parseLen(f(k).value); if (!(q[k] > 0)) { $('#caberr').textContent = `Check the value "${f(k).value}". Use inches, a fraction, or a number ending in mm.`; return; } }
      q.shelves = Math.max(0, Math.min(12, parseInt(f('shelves').value) || 0)); q.doors = +f('doors').value; q.drawers = +f('drawers').value;
      try { cabinetParts(q); } catch (err) { $('#caberr').textContent = err.message; return; } p = q; done(true); };
    d.showModal();
  });
}
async function editCabinet(gid) {
  const G = doc.groups[gid]; if (!G) return; let p; try { p = await cabinetDialog(G.params, 'Edit cabinet'); } catch (e) { return; }
  doc.objects.filter(o => o.group === gid).map(o => o.id).forEach(removeObj);
  const ids = makeCabinet(p, new THREE.Matrix4().fromArray(G.m), gid); setSel(ids); commit(); log(`${cabName(p)} rebuilt.`);
}
function partRows(onlySel) {
  const m = new Map(); doc.objects.forEach(o => { if (!((o.type === 'extrusion' && !o.smooth) || (o.type === 'mesh' && o.part)) || (onlySel && !sel.has(o.id))) return; const d = partDims(o), name = o.name || 'Part', key = name + '|' + o.layer + '|' + d.map(x => x.toFixed(3)).join('|'); const r = m.get(key) || { name, layer: o.layer, t: d[0], w: d[1], l: d[2], qty: 0 }; r.qty++; m.set(key, r); });
  return [...m.values()].sort((a, b) => a.name.localeCompare(b.name) || b.l - a.l);
}

/* ---------- panels ---------- */
function openTab(t) { $$('#tabs button[data-tab]').forEach(b => b.classList.toggle('on', b.dataset.tab === t)); $$('.tab').forEach(s => s.classList.toggle('on', s.id === 'tab-' + t)); $('#side').classList.add('open'); if (st.dock && st.dock.side === 'none' && !isPhone()) applyDock({ side: st.dockBack || 'right', w: st.dock.w }); refreshPanels(); sideTitle(); }
$$('#tabs button[data-tab]').forEach(b => b.onclick = () => openTab(b.dataset.tab));
$('#sideclose').onclick = () => $('#side').classList.remove('open');
$('#panelbtn').onclick = () => { if (isPhone()) $('#side').classList.toggle('open'); else dockMenu(); };
function refreshPanels() { refreshProps(); refreshLayers(); refreshParts(); }
function refreshProps() {
  const el = $('#tab-props'), ids = [...sel], objs = ids.map(byId).filter(Boolean);
  if (uiReady) sideTitle();
  if (!objs.length) { el.innerHTML = viewPropsHTML() + `<h3>Drawing</h3><div class="row"><label>Units</label><span>Inches</span></div><div class="row"><label>Objects</label><span>${doc.objects.length}</span></div>
    <div class="row"><label for="p-snap">Grid snap step</label><input type="text" id="p-snap" value="${esc(fmt(st.snapStep).replace('"', ''))}"></div>
    <div class="row"><label for="p-dimh">Dimension text</label><input type="text" id="p-dimh" value="${esc(fmt(doc.dimH).replace('"', ''))}"></div>
    <div class="btns"><button class="btn" data-c="SaveAs">Save drawing</button><button class="btn" data-c="Open">Open</button><button class="btn" data-c="Import">Import</button><button class="btn" data-c="ExportDXF">Export DXF</button><button class="btn" data-c="ExportSTL">Export STL</button><button class="btn" data-c="New">New</button><button class="btn" data-c="Options">Options</button><button class="btn" data-c="MouseAndKeys">Mouse and keys</button></div>`; wireViewProps();
    $('#p-snap').onchange = e => { const n = parseLen(e.target.value); if (n > 0) st.snapStep = n; refreshProps(); };
    $('#p-dimh').onchange = e => { const n = parseLen(e.target.value); if (n > 0) { setDimH(n); tcache.clear(); dirty = true; rebuildAll(); commit(); } };
    el.querySelectorAll('[data-c]').forEach(b => b.onclick = () => run(b.dataset.c)); return; }
  const gids = new Set(objs.map(o => o.group || '')), g = gids.size === 1 && [...gids][0] ? doc.groups[[...gids][0]] : null, one = objs.length === 1 ? objs[0] : null;
  const typeName = o => ({ polyline: o.closed ? 'Closed polyline' : o.pts && o.pts.length === 2 ? 'Line' : 'Polyline', circle: 'Circle', arc: 'Arc', spline: 'Curve', cloud: 'Point cloud', extrusion: 'Solid', mesh: o.part ? 'Solid' : 'Mesh', text: 'Text', dim: 'Dimension', point: 'Point' }[o.type]);
  let h = '';
  if (g && g.kind === 'cabinet') { const b = bboxOf(ids).getSize(V()); h += `<h3>Cabinet</h3><div class="row"><label>Name</label><span>${esc(g.name)}</span></div><div class="row"><label>Overall</label><span>${fmt(b.x)} × ${fmt(b.y)} × ${fmt(b.z)}</span></div><div class="row"><label>Parts</label><span>${objs.length}</span></div><div class="btns"><button class="btn pri" id="p-editcab">Edit cabinet…</button></div>`; }
  h += `<h3>Selection</h3><div class="row"><label>Objects</label><span>${objs.length}${one ? ' · ' + typeName(one) : ''}</span></div>`;
  const lays = new Set(objs.map(o => o.layer));
  h += `<div class="row"><label for="p-layer">Layer</label><select id="p-layer">${lays.size > 1 ? '<option value="">(varies)</option>' : ''}${doc.layers.map(l => `<option ${lays.size === 1 && lays.has(l.name) ? 'selected' : ''}>${esc(l.name)}</option>`).join('')}</select></div>`;
  const oc = objs.find(o => o.color); h += `<div class="row"><label for="p-col">Colour</label><span class="colrow"><input type="color" id="p-col" value="${esc((oc ? oc.color : layerOf(objs[0]).color).toLowerCase())}"><span>${oc ? 'Custom' : 'By layer'}</span>${oc ? '<button class="btn" id="p-colreset">By layer</button>' : ''}</span></div>`;
  if (one) { h += `<div class="row"><label for="p-name">Name</label><input type="text" id="p-name" value="${esc(one.name || '')}"></div>`;
    const bi = boxInfo(one); if (bi) h += '<h3>Sizes (type to change)</h3>' + bi.e.map((e, i) => `<div class="row"><label for="p-bx${i}">${bi.names[i]}</label><input type="text" id="p-bx${i}" value="${esc(fmt(e.length()).replace('"', ''))}"></div>`).join('');
    else if (one.type === 'extrusion' || (one.type === 'mesh' && one.part)) { const d = partDims(one); h += `<div class="row"><label>Thickness</label><span>${fmt(d[0])}</span></div><div class="row"><label>Width</label><span>${fmt(d[1])}</span></div><div class="row"><label>Length</label><span>${fmt(d[2])}</span></div>`; }
    if (one.type === 'polyline') { let L = 0; const p = one.pts.map(T); for (let i = 0; i < p.length - (one.closed ? 0 : 1); i++) L += p[i].distanceTo(p[(i + 1) % p.length]); h += `<div class="row"><label>Length</label><span>${fmt(L)}</span></div>`; }
    if (one.type === 'circle') h += `<div class="row"><label>Radius</label><span>${fmt(T(one.u).length())}</span></div>`;
    if (one.type === 'dim') h += `<div class="row"><label>Measures</label><span>${dimGeom(one).text}</span></div>`; }
  h += `<div class="btns"><button class="btn" data-c="Move">Move</button><button class="btn" data-c="Copy">Copy</button><button class="btn" data-c="Rotate">Rotate</button><button class="btn" data-c="Delete">Delete</button></div>`;
  el.innerHTML = h;
  const pe = $('#p-editcab'); if (pe) pe.onclick = () => editCabinet([...gids][0]);
  $('#p-layer').onchange = e => { if (!e.target.value) return; objs.forEach(o => { o.layer = e.target.value; paint(o.id); }); dirty = true; commit(); };
  $('#p-col').onchange = e => { objs.forEach(o => { o.color = e.target.value; paint(o.id); }); dirty = true; commit(); }; const pcr = $('#p-colreset'); if (pcr) pcr.onclick = () => { objs.forEach(o => { delete o.color; paint(o.id); }); dirty = true; commit(); };
  const pn = $('#p-name'); if (pn) pn.onchange = e => { one.name = e.target.value; dirty = true; commit(); };
  [0, 1, 2].forEach(i => { const el2 = $('#p-bx' + i); if (el2) el2.onchange = e => { const n = parseLen(e.target.value); if (n > 0) resizeBox(one, i, n); refreshProps(); }; });
  el.querySelectorAll('[data-c]').forEach(b => b.onclick = () => run(b.dataset.c));
}
// layer shortcuts: a number typed on the command line puts the selection on that layer, or makes the layer current. Numbers are remembered by layer name for new drawings
const layKeys = () => { try { return JSON.parse(localStorage.getItem('amario-cad-laykeys') || '{}') || {}; } catch (e) { return {}; } };
function fillLayKeys() { const K = layKeys(); doc.layers.forEach(l => { if (l.key === undefined && K[l.name] && !doc.layers.some(q => q.key === K[l.name])) l.key = K[l.name]; }); }
function setLayKey(l, txt) { const k = txt.trim(); if (k && !/^\d{1,6}$/.test(k)) { log('A layer shortcut is a whole number, such as 50.', true); return refreshLayers(); } const used = k && doc.layers.find(q => q !== l && q.key === k); if (used) { log(`${k} is already the shortcut for ${used.name}.`, true); return refreshLayers(); }
  l.key = k; const K = layKeys(); Object.keys(K).forEach(n => { if (K[n] === k) delete K[n]; }); if (k) K[l.name] = k; else delete K[l.name]; try { localStorage.setItem('amario-cad-laykeys', JSON.stringify(K)); } catch (e) {} dirty = true; commit(); log(k ? `Type ${k} to use layer ${l.name}.` : `${l.name} has no shortcut now.`); }
function layerKey(k) { fillLayKeys(); const l = doc.layers.find(q => q.key === k); if (!l) return false; const ids = [...sel].filter(byId); if (ids.length) { ids.forEach(id => { byId(id).layer = l.name; paint(id); }); log(`${ids.length} object${ids.length > 1 ? 's' : ''} moved to layer ${l.name}.`); } else { doc.current = l.name; log(`Current layer: ${l.name}.`); } dirty = true; commit(); refreshPanels(); draw(); return true; }
function refreshLayers() { fillLayKeys();
  { const lb = $('#laybtn'), L = layerBy(doc.current), sw = document.createElement('i'); lb.textContent = ''; sw.style.background = (L && L.color) || '#000'; lb.append(sw, doc.current); }
  const el = $('#tab-layers'); el.innerHTML = '<header class="lay layhead"><span title="Current layer"></span><span></span><span>Name</span><span title="Type this number on the command line to use the layer">Shortcut</span><span title="Visible">Vis</span><span title="Locked">Lock</span><span></span></header>';
  const order = [], walk = (parent, depth) => doc.layers.filter(l => (l.parent || null) === parent).forEach(l => { order.push([l, depth]); walk(l.name, depth + 1); }); walk(null, 0); doc.layers.forEach(l => { if (!order.some(x => x[0] === l)) order.push([l, 0]); });
  order.forEach(([l, depth]) => { const r = document.createElement('div'); r.className = 'lay';
    r.innerHTML = `<input type="radio" name="curlay" aria-label="Make ${esc(l.name)} current" ${doc.current === l.name ? 'checked' : ''}><input type="color" aria-label="Colour of ${esc(l.name)}" value="${esc(l.color.toLowerCase())}"><button type="button" class="lname" style="padding-left:${depth * 14}px" title="${esc(l.name)}: layer options">${esc(l.name)}${l.ltype && l.ltype !== 'Continuous' ? ' · ' + esc(l.ltype) : ''}</button><input type="text" class="lkey" inputmode="numeric" maxlength="6" placeholder="–" title="Shortcut number" aria-label="Shortcut number for ${esc(l.name)}" value="${esc(l.key || '')}"><input type="checkbox" title="Visible" aria-label="Show ${esc(l.name)}" ${l.visible ? 'checked' : ''}><input type="checkbox" title="Locked" aria-label="Lock ${esc(l.name)}" ${l.locked ? 'checked' : ''}><button type="button" class="ldel" aria-label="Options for ${esc(l.name)}">⋯</button>`;
    const [cur, col, nm, key, visb, lck, more] = r.children; key.onchange = () => setLayKey(l, key.value); key.onkeydown = e => { if (e.key === 'Enter') key.blur(); }; cur.onchange = () => { doc.current = l.name; dirty = true; commit(); };
    col.onchange = () => { l.color = col.value; dirty = true; repaintAll(); commit(); }; visb.onchange = () => { l.visible = visb.checked; dirty = true; repaintAll(); commit(); };
    lck.onchange = () => { l.locked = lck.checked; if (l.locked) setSel([...sel].filter(id => !isLocked(byId(id)))); dirty = true; repaintAll(); commit(); };
    nm.onclick = () => layerMenu(l, nm); more.onclick = () => layerMenu(l, more); el.appendChild(r); });
  const b = document.createElement('div'); b.className = 'btns'; b.innerHTML = '<button class="btn">Add layer…</button>'; b.firstChild.onclick = async () => { const n = await askName('New layer name', 'Layer ' + (doc.layers.length + 1)); if (n && !doc.layers.some(l => l.name === n)) { ensureLayer(n, colr('newLayer')); doc.current = n; dirty = true; commit(); } }; el.appendChild(b);
  const note = document.createElement('p'); note.className = 'note'; note.textContent = 'Type a shortcut number on the command line: selected objects move to that layer, or with nothing selected it becomes the current layer. Click a name to rename it, add a sublayer, or set its line type.'; el.appendChild(note);
}
function refreshParts() {
  const el = $('#tab-parts'), only = sel.size > 0, rows = partRows(only);
  if (!rows.length) { el.innerHTML = '<p class="note">No flat parts yet. Run the Cabinet command or draw a Box, and the parts show up here with their sizes.</p>'; return; }
  el.innerHTML = `<p class="note">${only ? 'Parts in the selection.' : 'All parts in the drawing.'} Sizes are finished sizes with no joinery or edge banding allowance.</p><table class="parts"><thead><tr><th>Part</th><th>Qty</th><th>Thick</th><th>Width</th><th>Length</th></tr></thead><tbody>${rows.map(r => `<tr><td>${esc(r.name)}</td><td>${r.qty}</td><td>${fmt(r.t)}</td><td>${fmt(r.w)}</td><td>${fmt(r.l)}</td></tr>`).join('')}</tbody></table><div class="btns"><button class="btn" id="partscsv">Save as CSV</button></div>`;
  $('#partscsv').onclick = () => saveFile('part-list.csv', 'Part,Material,Qty,Thickness,Width,Length\n' + rows.map(r => [r.name, r.layer, r.qty, r6(r.t), r6(r.w), r6(r.l)].join(',')).join('\n'), 'Part list');
}
function askName(title, def) { return new Promise(res => { const d = $('#namedlg'); $('#nametitle').textContent = title; $('#nameinput').value = def || ''; const done = v => { d.close(); res(v); }; $('#nameform').onsubmit = e => { e.preventDefault(); done($('#nameinput').value.trim()); }; $('#namecancel').onclick = () => done(null); d.oncancel = e => { e.preventDefault(); done(null); }; d.showModal(); }); }

/* ---------- save / export ---------- */
let dl = null; try { if (window.claude && window.claude.use) window.claude.use('downloads').then(x => dl = x, () => {}); } catch (e) {}
// on an ordinary website the browser saves the file itself, with its real extension
const webSave = !window.claude; if (webSave) dl = { save: async ({ filename, data }) => { const u = URL.createObjectURL(new Blob([data], { type: 'application/octet-stream' })), a = document.createElement('a'); a.href = u; a.download = filename; document.body.appendChild(a); a.click(); a.remove(); setTimeout(() => URL.revokeObjectURL(u), 60000); } };
async function saveFile(filename, text, title, note) {
  if (dl) { try { await dl.save({ filename, data: text }); log(`Saved ${filename}.` + (note ? ' ' + note : '')); return; } catch (e) { if (e && e.code === 'declined') return log('Save cancelled.'); } }
  $('#txttitle').textContent = title; $('#txtnote').textContent = 'Saving a file is not available in this view, so copy the text instead.' + (note ? ' ' + note : ''); $('#txtarea').value = text; $('#txtdlg').showModal();
}
$('#txtclose').onclick = () => $('#txtdlg').close();
$('#txtcopy').onclick = async () => { try { await navigator.clipboard.writeText($('#txtarea').value); $('#txtcopy').textContent = 'Copied'; } catch (e) { $('#txtarea').select(); $('#txtcopy').textContent = 'Select all, then copy'; } setTimeout(() => $('#txtcopy').textContent = 'Copy', 1500); };
// AutoCAD's own colour numbers, nearest match
const aciOf = hex => { const c = new THREE.Color(hex || '#000'), r = c.r * 255, g = c.g * 255, b = c.b * 255, P = { 1: [255, 0, 0], 2: [255, 255, 0], 3: [0, 255, 0], 4: [0, 255, 255], 5: [0, 0, 255], 6: [255, 0, 255], 7: [0, 0, 0], 8: [128, 128, 128], 9: [192, 192, 192], 30: [255, 127, 0], 40: [255, 191, 0], 41: [255, 223, 127], 43: [165, 145, 82], 52: [165, 165, 0], 94: [0, 127, 0], 134: [0, 127, 127], 174: [0, 0, 127], 200: [191, 0, 255], 14: [127, 0, 0], 34: [127, 63, 0], 33: [165, 124, 82] }; let best = 7, bd = 1e9; for (const k in P) { const d = (P[k][0] - r) ** 2 + (P[k][1] - g) ** 2 + (P[k][2] - b) ** 2; if (d < bd) { bd = d; best = k; } } return String(best); };
function toDXF() {
  const n = x => String(r6(x)), names = {}, lay = o => names[o.layer] || '0', used = new Set(); doc.layers.forEach(l => { let k = l.name.replace(/[^\w$-]/g, '_') || '_', i = 1; const k0 = k; while (used.has(k.toUpperCase())) k = k0 + '_' + i++; used.add(k.toUpperCase()); names[l.name] = k; });
  const bb = bboxOf(doc.objects.map(o => o.id)); if (bb.isEmpty()) bb.set(V(), V(1, 1, 1));
  const out = ['0', 'SECTION', '2', 'HEADER', '9', '$ACADVER', '1', 'AC1009', '9', '$INSUNITS', '70', '1', '9', '$EXTMIN', '10', n(bb.min.x), '20', n(bb.min.y), '30', n(bb.min.z), '9', '$EXTMAX', '10', n(bb.max.x), '20', n(bb.max.y), '30', n(bb.max.z), '0', 'ENDSEC', '0', 'SECTION', '2', 'TABLES', '0', 'TABLE', '2', 'LTYPE', '70', '1', '0', 'LTYPE', '2', 'CONTINUOUS', '70', '0', '3', 'Solid line', '72', '65', '73', '0', '40', '0.0', '0', 'ENDTAB', '0', 'TABLE', '2', 'LAYER', '70', String(doc.layers.length)];
  doc.layers.forEach(l => out.push('0', 'LAYER', '2', names[l.name], '70', l.locked ? '4' : '0', '62', (l.visible === false ? '-' : '') + aciOf(l.color), '6', 'CONTINUOUS')); out.push('0', 'ENDTAB', '0', 'ENDSEC', '0', 'SECTION', '2', 'ENTITIES');
  const xyz = (p, c = 0) => [String(10 + c), n(p.x), String(20 + c), n(p.y), String(30 + c), n(p.z)], flat = pts => pts.every(p => Math.abs(p.z - pts[0].z) < 1e-6), Z = V(0, 0, 1);
  const poly = (pts, closed, H) => { if (pts.length < 2) return; if (pts.length === 2 && !closed) return out.push('0', 'LINE', ...H, ...xyz(pts[0]), ...xyz(pts[1], 1)); const f = flat(pts); out.push('0', 'POLYLINE', ...H, '66', '1', '10', '0', '20', '0', '30', f ? n(pts[0].z) : '0', '70', String((closed ? 1 : 0) + (f ? 0 : 8))); pts.forEach(p => out.push('0', 'VERTEX', ...H.slice(0, 2), ...xyz(p), '70', f ? '0' : '32')); out.push('0', 'SEQEND', ...H.slice(0, 2)); };
  const text = (s, p, x, hh, H) => out.push('0', 'TEXT', ...H, ...xyz(p), '40', n(hh), '1', String(s).replace(/[\r\n]+/g, ' ').replace(/Ø/g, '%%c').replace(/°/g, '%%d'), '50', n(Math.atan2(x.y, x.x) * 180 / Math.PI));
  doc.objects.forEach(o => { const H = ['8', lay(o)]; if (o.color) H.push('62', aciOf(o.color));
    if (o.type === 'point') return out.push('0', 'POINT', ...H, ...xyz(T(o.p)));
    if (o.type === 'cloud') { const P = meshWorld(o); for (let i = 0; i < P.length; i += 3) out.push('0', 'POINT', ...H, '10', n(P[i]), '20', n(P[i + 1]), '30', n(P[i + 2])); return; }
    if ((o.type === 'circle' || o.type === 'arc') && T(o.u).cross(T(o.v)).normalize().z > 0.9999) { const deg = a => { const q = Math.atan2(T(o.u).y * Math.cos(a) + T(o.v).y * Math.sin(a), T(o.u).x * Math.cos(a) + T(o.v).x * Math.sin(a)) * 180 / Math.PI; return n(q < 0 ? q + 360 : q); }; return out.push('0', o.type === 'arc' ? 'ARC' : 'CIRCLE', ...H, ...xyz(T(o.c)), '40', n(T(o.u).length()), ...(o.type === 'arc' ? ['50', deg(o.a0), '51', deg(o.a1)] : [])); }
    if (isSolid(o)) { const P = solidTris(o), key = i => Math.round(P[i] * 1e4) + ',' + Math.round(P[i + 1] * 1e4) + ',' + Math.round(P[i + 2] * 1e4), nr = i => { const a = V().fromArray(P, i), b = V().fromArray(P, i + 3).sub(a), c = V().fromArray(P, i + 6).sub(a); return b.cross(c).normalize(); }, E = new Map(), N = []; for (let i = 0; i < P.length; i += 9) { N.push(nr(i)); for (let k = 0; k < 3; k++) E.set(key(i + k * 3) + '>' + key(i + (k + 1) % 3 * 3), i / 9); }
      for (let i = 0; i < P.length; i += 9) { let inv = 0; for (let k = 0; k < 3; k++) { const j = E.get(key(i + (k + 1) % 3 * 3) + '>' + key(i + k * 3)); if (j !== undefined && N[j].dot(N[i / 9]) > 0.9999) inv |= [1, 2, 8][k]; } const v = k => V().fromArray(P, i + k * 3); out.push('0', '3DFACE', ...H, ...xyz(v(0)), ...xyz(v(1), 1), ...xyz(v(2), 2), ...xyz(v(2), 3), '70', String(inv | 4)); } return; }
    if (o.type === 'text') return text(o.s, T(o.p), T(o.x), o.h, H);
    if (o.type === 'dim') { const G = dimGeom(o); G.lines.forEach(l => poly(l.pts, !!l.closed, H)); if (G.text) text(G.text, G.mid.clone().addScaledVector(G.x, -textW(G.text, G.h) / 2).addScaledVector(G.y, -G.h / 2), G.x, G.h, H); return; }
    tess(o).L.forEach(l => poly(l.pts, !!l.closed, H)); });
  out.push('0', 'ENDSEC', '0', 'EOF'); return out.join('\r\n') + '\r\n';
}

/* ---------- Python scripting ---------- */
const P3 = p => { const a = Array.from(p || []); return [+a[0] || 0, +a[1] || 0, +a[2] || 0]; };
const IDS = x => (typeof x === 'string' ? [x] : Array.from(x || [])).flatMap(id => !byId(id) && doc.groups[id] ? doc.objects.filter(o => o.group === id).map(o => o.id) : [id]);
const trans = v => new THREE.Matrix4().makeTranslation(v[0], v[1], v[2]);
window.CADAPI = {
  addPoint: p => addObj({ type: 'point', p: P3(p) }).id,
  addLine: (a, b) => addObj({ type: 'polyline', pts: [P3(a), P3(b)], closed: false }).id,
  addPolyline: (pts, closed) => addObj({ type: 'polyline', pts: Array.from(pts).map(P3), closed: !!closed }).id,
  addCircle: (c, r) => addObj(circleObj(T(P3(c)), r, CP[0])).id,
  addRect: (c, w, h) => { c = P3(c); return addObj({ type: 'polyline', closed: true, pts: [c, [c[0] + w, c[1], c[2]], [c[0] + w, c[1] + h, c[2]], [c[0], c[1] + h, c[2]]] }).id; },
  addBox: (c, w, d, h) => { c = P3(c); return addObj({ type: 'extrusion', pts: [c, [c[0] + w, c[1], c[2]], [c[0] + w, c[1] + d, c[2]], [c[0], c[1] + d, c[2]]], dir: [0, 0, h] }).id; },
  addCylinder: (c, r, h) => addObj({ type: 'extrusion', smooth: true, pts: arcPts(circleObj(T(P3(c)), r, CP[0])).map(A), dir: [0, 0, h] }).id,
  addExtrusion: (pts, dir) => addObj({ type: 'extrusion', pts: Array.from(pts).map(P3), dir: P3(dir) }).id,
  extrude: (id, dir) => { const o = byId(id); if (!o || !((o.type === 'polyline' && o.closed) || o.type === 'circle')) throw new Error('ExtrudeCurveStraight needs a closed curve'); return addObj({ type: 'extrusion', smooth: o.type === 'circle', pts: (o.type === 'circle' ? arcPts(o) : o.pts.map(T)).map(A), dir: P3(dir), layer: o.layer }).id; },
  move: (ids, v) => { xformIds(IDS(ids), trans(P3(v))); },
  copy: (ids, v) => cloneIds(IDS(ids), trans(P3(v))),
  rotate: (ids, c, deg, copy) => { const M = rotM(T(P3(c)), V(0, 0, 1), deg); return copy ? cloneIds(IDS(ids), M) : (xformIds(IDS(ids), M), IDS(ids)); },
  scale: (ids, c, f) => { c = P3(c); xformIds(IDS(ids), trans(c).multiply(new THREE.Matrix4().makeScale(f, f, f)).multiply(trans(c.map(x => -x)))); },
  mirror: (ids, a, b, copy) => { const M = mirrorM(T(P3(a)), T(P3(b)), V(0, 0, 1)); return copy ? cloneIds(IDS(ids), M) : (xformIds(IDS(ids), M), IDS(ids)); },
  remove: ids => { IDS(ids).forEach(removeObj); },
  all: () => doc.objects.map(o => o.id), selected: () => [...sel], select: ids => setSel(IDS(ids), 'add'), unselect: () => setSel([]),
  addLayer: (name, color) => ensureLayer(name || 'Layer ' + (doc.layers.length + 1), color || null).name,
  currentLayer: name => { const old = doc.current; if (name) { ensureLayer(name); doc.current = name; dirty = true; } return old; },
  objectLayer: (id, name) => { const o = byId(id); if (!o) return null; const old = o.layer; if (name) { ensureLayer(name); o.layer = name; touch(o); } return old; },
  objectName: (id, name) => { const o = byId(id); if (!o) return null; const old = o.name || ''; if (name != null) { o.name = name; dirty = true; } return old; },
  bbox: ids => { const b = bboxOf(IDS(ids)); return b.isEmpty() ? null : [A(b.min), A(b.max)]; },
  kind: id => { const o = byId(id); return o ? o.type : null; }, closed: id => { const o = byId(id); return !!o && (o.type === 'circle' || (o.type === 'polyline' && o.closed)); },
  cabinet: q => { const p = Object.assign({}, lastCab, TYPE_DEF[q.type || 'base'] || {}, { type: q.type || 'base' }); const map = { width: 'W', height: 'H', depth: 'D', thickness: 't', back_thickness: 'bt', door_thickness: 'dt', toe_kick_height: 'tk', toe_kick_recess: 'tr' };
    Object.keys(q).forEach(k => { if (k === 'at' || k === 'type') return; const kk = map[k] || (k === 'joinery' ? 'joint' : k); if (!(kk in p)) throw new Error('Unknown cabinet setting: ' + k); p[kk] = kk === 'joint' ? String(q[k]) : +q[k]; }); const at = P3(q.at); return makeCabinet(p, trans(at)); },
  parts: () => partRows(false).map(r => ({ name: r.name, material: r.layer, qty: r.qty, thickness: r6(r.t), width: r6(r.w), length: r6(r.l) })),
  bool: (kind, a, b) => boolOp(kind, IDS(a), b ? IDS(b) : null),
  addText: (s, p, h) => addObj({ type: 'text', s: String(s), p: P3(p), h: +h || doc.dimH, x: [1, 0, 0], y: [0, 1, 0] }).id,
  fmt, log: s => log(String(s)), zoom: () => zoomExtents()
};
const EXAMPLES = {
  'Example: run of base cabinets': `import amario

# A run of base cabinets along the back wall, left to right.
x = 0
for width in [18, 30, 36, 15]:
    kind = 'drawer' if width == 15 else 'base'
    amario.cabinet(kind, at=(x, 0, 0), width=width, doors=1 if width < 24 else 2)
    x += width

print('Run length:', amario.fmt(x))
for p in amario.parts():
    print(p['qty'], 'x', p['name'], amario.fmt(p['width']), 'x', amario.fmt(p['length']))
`,
  'Example: 32mm shelf pin holes': `import rhinoscriptsyntax as rs

# Two rows of 5mm shelf pin holes on a 30" tall side panel, 32mm apart.
mm = 1 / 25.4
rs.AddLayer('Drilling', (220, 40, 40))
rs.CurrentLayer('Drilling')
panel = rs.AddRectangle((0, 0, 0), 23.25, 30)
rs.ObjectLayer(panel, 'M_PLYWOOD')

for row_x in (37 * mm, 23.25 - 37 * mm):
    y = 6
    while y <= 24:
        rs.AddCircle((row_x, y, 0), 2.5 * mm)
        y += 32 * mm
rs.CurrentLayer('Default')
print('Holes drawn on layer Drilling')
`,
  'Example: side panel with real pin holes': `import rhinoscriptsyntax as rs
import amario

# A 3/4" side panel with 5mm shelf pin holes drilled 1/2" deep (real solid cuts).
mm = 1 / 25.4
rs.CurrentLayer('M_PLYWOOD')
panel = amario.box((0, 0, 0), 23.25, 30, 0.75)
drills = []
for x in (37 * mm, 23.25 - 37 * mm):
    y = 6
    while y <= 24:
        drills.append(amario.cylinder((x, y, 0.25), 2.5 * mm, 0.5))
        y += 32 * mm
panel = rs.BooleanDifference(panel, drills)[0]
rs.ObjectName(panel, 'Drilled side')
rs.CurrentLayer('Default')
print(len(drills), 'holes drilled')
`,
  'Example: slatted panel': `import rhinoscriptsyntax as rs
import amario

# Vertical slats on a backer board.
width, height, slat, gap = 48, 30, 1.5, 0.75
rs.CurrentLayer('M_PLYWOOD')
amario.box((0, 0, 0), width, 0.5, height)
x = gap
while x + slat <= width:
    s = amario.box((x, -0.75, 0), slat, 0.75, height)
    rs.ObjectName(s, 'Slat')
    x += slat + gap
rs.CurrentLayer('Default')
`
};
let py = null, pyLoading = null;
const PYFILES = ['rhinoscriptsyntax.py', 'scriptcontext.py', 'amario.py', '_amrun.py', 'Rhino/__init__.py', 'Rhino/Geometry.py', 'Eto/__init__.py', 'Eto/Forms.py', 'Eto/Drawing.py', 'amario_bridge.py', 'System/__init__.py', 'System/Drawing.py', 'System/IO.py', 'System/Collections/__init__.py', 'System/Collections/Generic.py', 'System/Threading/__init__.py', 'System/Threading/Tasks.py', 'System/Windows/__init__.py', 'Rhino/DocObjects.py', 'Rhino/Input/__init__.py', 'Rhino/Input/Custom.py', 'clr.py', 'Grasshopper.py', 'ghpythonlib.py', 'rhinoinside.py'];
function loadScript(src) { return new Promise((res, rej) => { const s = document.createElement('script'); s.src = src; s.onload = res; s.onerror = () => rej(new Error('Could not load ' + src)); document.head.appendChild(s); }); }
async function ensurePy() {
  if (py) return py; if (pyLoading) return pyLoading;
  pyLoading = (async () => { pyStat('Loading Python (first run only, about 10 MB)…'); const base = 'https://cdn.jsdelivr.net/pyodide/v0.26.4/full/';
    await loadScript(base + 'pyodide.js'); const p = await window.loadPyodide({ indexURL: base });
    p.setStdout({ batched: s => log(s) }); p.setStderr({ batched: s => log(s, true) });
    p.FS.mkdirTree('/lib/amario/Rhino'); p.FS.mkdirTree('/lib/amario/Eto'); ['Rhino/Input', 'System/Collections', 'System/Threading', 'System/Windows'].forEach(d => p.FS.mkdirTree('/lib/amario/' + d)); p.FS.mkdirTree('/files'); for (const f of PYFILES) { const r = await fetch('py/' + f + '.txt', { cache: 'no-cache' }); if (!r.ok) throw new Error('a Python support file is missing: ' + f); p.FS.writeFile('/lib/amario/' + f, await r.text()); } p.runPython("import sys; sys.path.insert(0, '/lib/amario')");
    py = p; return p; })();
  try { return await pyLoading; } catch (e) { pyLoading = null; throw e; }
}
/* ---------- meshes, text, solid kernel ---------- */
const IDM = [1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1];
const MESH = new Map(); let meshSeq = 0;
const putMesh = f => { const id = 'm' + Date.now().toString(36) + '_' + (meshSeq++); MESH.set(id, f); return id; };
function b64(f) { const u = new Uint8Array(f.buffer, f.byteOffset, f.byteLength); let s = ''; for (let i = 0; i < u.length; i += 0x8000) s += String.fromCharCode.apply(null, u.subarray(i, i + 0x8000)); return btoa(s); }
function unb64(s) { const b = atob(s), u = new Uint8Array(b.length); for (let i = 0; i < b.length; i++) u[i] = b.charCodeAt(i); return new Float32Array(u.buffer); }
function serialize(limit) { const d = Object.assign({}, doc, { meshes: {} }); let n = 0; doc.objects.concat(Object.values(doc.blocks || {}).flatMap(b => b.objs)).forEach(o => { if (o.type !== 'mesh' && o.type !== 'cloud') return; [o.data, o.cdata].forEach(k => { if (k && MESH.has(k) && !d.meshes[k]) { const f = MESH.get(k); n += f.byteLength; if (!limit || n <= limit) d.meshes[k] = b64(f); } }); }); return JSON.stringify(d); }
function adopt(d) { if (d.meshes) { for (const [k, v] of Object.entries(d.meshes)) if (!MESH.has(k)) { try { MESH.set(k, unb64(v)); } catch (e) {} } delete d.meshes; } d.objects = d.objects.filter(o => (o.type !== 'mesh' && o.type !== 'cloud') || MESH.has(o.data)); return d; }
function meshWorld(o) {
  const f = MESH.get(o.data) || new Float32Array(0); if (!o.m) return f;
  const M = new THREE.Matrix4().fromArray(o.m), out = new Float32Array(f.length), v = V(), flip = M.determinant() < 0;
  for (let i = 0; i < f.length; i += 3) { v.set(f[i], f[i + 1], f[i + 2]).applyMatrix4(M); out[i] = v.x; out[i + 1] = v.y; out[i + 2] = v.z; }
  if (flip && o.type === 'mesh') for (let i = 0; i < out.length; i += 9) for (let k = 0; k < 3; k++) { const s = out[i + 3 + k]; out[i + 3 + k] = out[i + 6 + k]; out[i + 6 + k] = s; }
  return out;
}
function meshTess(o, t) {
  const P = meshWorld(o), v = V(), bb = new THREE.Box3(); t.P = P; t.bb = bb;
  for (let i = 0; i < P.length; i += 3) bb.expandByPoint(v.set(P[i], P[i + 1], P[i + 2]));
  if (P.length / 9 > 150000) return;
  const g = new THREE.BufferGeometry(); g.setAttribute('position', new THREE.BufferAttribute(P, 3)); const eg = new THREE.EdgesGeometry(g, 12), e = eg.attributes.position.array; t.E = e; g.dispose();
  if (e.length / 6 > 12000) return; const seen = new Set();
  for (let i = 0; i < e.length; i += 6) { const a = V(e[i], e[i + 1], e[i + 2]), b = V(e[i + 3], e[i + 4], e[i + 5]); t.L.push({ pts: [a, b] }); t.mids.push(a.clone().add(b).multiplyScalar(0.5));
    [a, b].forEach(p => { const k = Math.round(p.x * 1e3) + ',' + Math.round(p.y * 1e3) + ',' + Math.round(p.z * 1e3); if (!seen.has(k)) { seen.add(k); t.ends.push(p); } }); }
}
const canon = v => { if (v.x < -1e-9 || (Math.abs(v.x) < 1e-9 && (v.y < -1e-9 || (Math.abs(v.y) < 1e-9 && v.z < 0)))) v.negate(); return v; };
function meshDims(o) {
  const t = tess(o), P = t.P, a = V(), b = V(), c = V(), bins = new Map(), key = n => Math.round(n.x * 100) + ',' + Math.round(n.y * 100) + ',' + Math.round(n.z * 100);
  for (let i = 0; i < P.length; i += 9) { a.fromArray(P, i); b.fromArray(P, i + 3); c.fromArray(P, i + 6); const n = b.clone().sub(a).cross(c.clone().sub(a)), ar = n.length(); if (ar < 1e-12) continue; canon(n.divideScalar(ar)); const k = key(n), e = bins.get(k) || { n: n.clone(), w: 0 }; e.w += ar; bins.set(k, e); }
  let n = V(0, 0, 1), bw = -1; bins.forEach(e => { if (e.w > bw) { bw = e.w; n = e.n; } });
  const eb = new Map(); t.L.forEach(l => { const d = l.pts[1].clone().sub(l.pts[0]), len = d.length(); if (len < 1e-9) return; d.divideScalar(len); if (Math.abs(d.dot(n)) > 0.02) return; canon(d); const k = key(d), e = eb.get(k) || { n: d.clone(), w: 0 }; e.w += len; eb.set(k, e); });
  let u = null; bw = -1; eb.forEach(e => { if (e.w > bw) { bw = e.w; u = e.n; } });
  if (!u) u = Math.abs(n.x) < 0.9 ? V(1, 0, 0) : V(0, 1, 0); u = u.clone().addScaledVector(n, -u.dot(n)).normalize(); const w = n.clone().cross(u), lo = [1e9, 1e9, 1e9], hi = [-1e9, -1e9, -1e9];
  for (let i = 0; i < P.length; i += 3) { a.fromArray(P, i); [a.dot(n), a.dot(u), a.dot(w)].forEach((x, j) => { lo[j] = Math.min(lo[j], x); hi[j] = Math.max(hi[j], x); }); }
  return [hi[0] - lo[0], hi[1] - lo[1], hi[2] - lo[2]].sort((x, y) => x - y);
}
// closed, outward-facing triangles for an extrusion (also what the solid kernel takes)
function extrusionTris(o) {
  let b = o.pts.map(T); const d = T(o.dir), n = newell(b), u = b[1].clone().sub(b[0]).normalize(), v = n.clone().cross(u);
  const c2 = b.map(p => { const q = p.clone().sub(b[0]); return new THREE.Vector2(q.dot(u), q.dot(v)); });
  const sg = n.dot(d) >= 0 ? 1 : -1, tris = THREE.ShapeUtils.triangulateShape(c2.slice(), []), pos = [], push = p => pos.push(p.x, p.y, p.z);
  tris.forEach(t => { const [i, j, k] = t, ccw = (c2[j].x - c2[i].x) * (c2[k].y - c2[i].y) - (c2[j].y - c2[i].y) * (c2[k].x - c2[i].x) > 0;
    const up = ccw ? [i, j, k] : [i, k, j], dn = [up[0], up[2], up[1]]; // up = counter-clockwise about n
    (sg > 0 ? dn : up).forEach(q => push(b[q])); (sg > 0 ? up : dn).forEach(q => push(b[q].clone().add(d))); });
  for (let i = 0; i < b.length; i++) { const a = b[i], c = b[(i + 1) % b.length], a2 = a.clone().add(d), cc = c.clone().add(d); if (sg > 0) { push(a); push(c); push(cc); push(a); push(cc); push(a2); } else { push(a); push(cc); push(c); push(a); push(a2); push(cc); } }
  return new Float32Array(pos);
}
const textCtx = document.createElement('canvas').getContext('2d');
const textW = (s, h) => { textCtx.font = '500 64px "IBM Plex Sans",sans-serif'; return h * (textCtx.measureText(s).width + 16) / 64; };
function textMesh(str, h) {
  const c = document.createElement('canvas'), x = c.getContext('2d'), px = 64; x.font = `500 ${px}px "IBM Plex Sans",sans-serif`;
  const w = Math.ceil(x.measureText(str).width) + 16; c.width = w; c.height = px * 1.3;
  x.font = `500 ${px}px "IBM Plex Sans",sans-serif`; x.fillStyle = '#fff'; x.textBaseline = 'middle'; x.textAlign = 'center'; x.fillText(str, w / 2, c.height / 2);
  const tex = new THREE.CanvasTexture(c); tex.minFilter = THREE.LinearFilter;
  const m = new THREE.Mesh(new THREE.PlaneGeometry(h * 1.3 * w / c.height, h * 1.3), new THREE.MeshBasicMaterial({ map: tex, transparent: true, side: THREE.DoubleSide, depthWrite: false })); m.matrixAutoUpdate = false; return m;
}
function textGeom(o) { const x = T(o.x), y = T(o.y), n = x.clone().cross(y).normalize(), p = T(o.p), w = textW(o.s, o.h), hh = o.h * 1.3; return { x, y, n, rect: [p, p.clone().addScaledVector(x, w), p.clone().addScaledVector(x, w).addScaledVector(y, hh), p.clone().addScaledVector(y, hh)], mid: p.clone().addScaledVector(x, w / 2).addScaledVector(y, hh / 2) }; }

let K = null, kLoading = null;
function ensureKernel() { if (K) return Promise.resolve(K); kLoading = kLoading || import('./manifold.js').then(async m => { const w = await m.default(); w.setup(); K = w; return w; }); return kLoading; }
const isSolid = o => o && (o.type === 'extrusion' || o.type === 'mesh');
function toMan(o) {
  const P = o.type === 'mesh' ? meshWorld(o) : extrusionTris(o), map = new Map(), vp = [], tv = [];
  for (let i = 0; i < P.length; i += 9) { const ix = [0, 3, 6].map(k => { const key = Math.round(P[i + k] * 1e4) + ',' + Math.round(P[i + k + 1] * 1e4) + ',' + Math.round(P[i + k + 2] * 1e4); let j = map.get(key); if (j === undefined) { j = vp.length / 3; map.set(key, j); vp.push(P[i + k], P[i + k + 1], P[i + k + 2]); } return j; }); if (ix[0] !== ix[1] && ix[1] !== ix[2] && ix[0] !== ix[2]) tv.push(...ix); }
  try { return new K.Manifold(new K.Mesh({ numProp: 3, vertProperties: new Float32Array(vp), triVerts: new Uint32Array(tv) })); } catch (e) { throw new Error('one of the objects is not a closed solid, so it cannot be used in a boolean'); }
}
function fromMan(m) { const g = m.getMesh(), vp = g.vertProperties, np = g.numProp, tv = g.triVerts, out = new Float32Array(tv.length * 3); for (let i = 0; i < tv.length; i++) { out[i * 3] = vp[tv[i] * np]; out[i * 3 + 1] = vp[tv[i] * np + 1]; out[i * 3 + 2] = vp[tv[i] * np + 2]; } return out; }
function becomeMesh(o, f) { ['pts', 'dir', 'smooth', 'm'].forEach(k => delete o[k]); o.type = 'mesh'; o.data = putMesh(f); o.part = true; touch(o); }
function boolOp(kind, idsA, idsB) {
  if (!K) throw new Error('the solid kernel has not loaded yet; try again in a moment');
  const A_ = idsA.map(byId).filter(isSolid), B_ = (idsB || []).map(byId).filter(isSolid), live = [];
  const man = o => { const m = toMan(o); live.push(m); return m; }; const out = [];
  try {
    if (kind === 'difference') { if (!A_.length || !B_.length) throw new Error('pick solids to cut from and solids to cut with'); const cut = K.Manifold.union(B_.map(man)); live.push(cut);
      A_.forEach(o => { const r = K.Manifold.difference([man(o), cut]); live.push(r); if (r.numTri() === 0) removeObj(o.id); else { becomeMesh(o, fromMan(r)); out.push(o.id); } }); B_.forEach(o => removeObj(o.id)); }
    else { const all = A_.concat(B_); if (all.length < 2) throw new Error('pick at least two solids'); const r = K.Manifold[kind](all.map(man)); live.push(r);
      if (r.numTri() === 0) { if (kind === 'intersection') throw new Error('the solids do not overlap'); } else { becomeMesh(all[0], fromMan(r)); out.push(all[0].id); all.slice(1).forEach(o => removeObj(o.id)); } }
  } finally { live.forEach(m => { try { m.delete(); } catch (e) {} }); }
  return out;
}
async function boolCmd(kind) {
  await ensureKernel().catch(() => { throw new Error('the solid kernel could not load'); });
  const a = await getObjects(kind === 'difference' ? 'Select solids to cut from' : 'Select solids', isSolid); let b = null;
  if (kind === 'difference') { setSel([]); await ask({ kind: 'objects', prompt: 'Select solids to cut with' }); b = [...sel].filter(id => isSolid(byId(id)) && !a.includes(id)); }
  const out = boolOp(kind, a, b); setSel(out); log(out.length ? 'Boolean done.' : 'Nothing left after the boolean.');
}
def('BooleanUnion', () => boolCmd('union'), ['union', 'bu']);
def('BooleanDifference', () => boolCmd('difference'), ['difference', 'bd', 'subtract']);
def('BooleanIntersection', () => boolCmd('intersection'), ['intersection', 'bi']);

/* ---------- more commands ---------- */
const isCurve = o => o && (o.type === 'polyline' || o.type === 'circle' || o.type === 'arc' || o.type === 'spline');
def('Text', async () => { const cp = cpx(), p = await needPoint('Start point of text'); const h = await getNumber('Text height', doc.dimH); const r = await ask({ kind: 'string', prompt: 'Text' }); if (!r.str) throw new Cancel(); addObj({ type: 'text', p: A(p), s: r.str, h, x: A(cp.x), y: A(cp.y) }); });
def('Group', async () => { const ids = await getObjects('Select objects to group'); const g = 'g' + (doc.nextId++); doc.groups[g] = { kind: 'group', name: 'Group' }; ids.forEach(id => byId(id).group = g); dirty = true; log(`Grouped ${ids.length} objects.`); });
def('Ungroup', async () => { const ids = await getObjects('Select groups to ungroup'); ids.forEach(id => delete byId(id).group); dirty = true; log('Ungrouped. A cabinet that is ungrouped can no longer be resized with Edit cabinet.'); });
def('Explode', async () => { const ids = await getObjects('Select objects to explode'); let n = 0; ids.forEach(id => { const o = byId(id); if (o.group) { delete o.group; n++; dirty = true; }
  if (o.type === 'cloud') { const P = meshWorld(o); if (P.length / 3 > 5000) { log('That point cloud has too many points to explode (limit 5000).'); return; } for (let i = 0; i < P.length; i += 3) addObj({ type: 'point', p: [P[i], P[i + 1], P[i + 2]], layer: o.layer }); removeObj(id); n++; return; }
  if (o.type === 'polyline' && o.pts.length > 2) { const c = o.pts.length - (o.closed ? 0 : 1); for (let i = 0; i < c; i++) addObj({ type: 'polyline', pts: [o.pts[i], o.pts[(i + 1) % o.pts.length]], closed: false, layer: o.layer }); removeObj(id); n++; } }); setSel([]); log(n ? 'Exploded.' : 'Nothing to explode.'); });
def('Join', async () => {
  const ids = await getObjects('Select lines and polylines to join', o => o.type === 'polyline' && !o.closed); const chains = ids.map(id => byId(id).pts.map(p => p.slice())), near = (a, b) => T(a).distanceTo(T(b)) < 1e-3; let merged = true;
  while (merged) { merged = false; outer: for (let i = 0; i < chains.length; i++) for (let j = i + 1; j < chains.length; j++) { const a = chains[i], b = chains[j]; let r = null;
    if (near(a[a.length - 1], b[0])) r = a.concat(b.slice(1)); else if (near(a[a.length - 1], b[b.length - 1])) r = a.concat(b.slice().reverse().slice(1)); else if (near(a[0], b[b.length - 1])) r = b.concat(a.slice(1)); else if (near(a[0], b[0])) r = b.slice().reverse().concat(a.slice(1));
    if (r) { chains[i] = r; chains.splice(j, 1); merged = true; break outer; } } }
  if (chains.length === ids.length) return log('Those curves do not touch end to end.'); const layer = byId(ids[0]).layer; ids.forEach(removeObj);
  const out = chains.map(c => { const closed = c.length > 3 && near(c[0], c[c.length - 1]); return addObj({ type: 'polyline', pts: closed ? c.slice(0, -1) : c, closed, layer }).id; }); setSel(out); log(`Joined into ${out.length} curve${out.length > 1 ? 's' : ''}.`);
}, ['j']);
def('Array', async () => { const ids = await getObjects('Select objects to array'); const n = Math.round(await getNumber('Number of copies', 3, { plain: true })); if (!(n > 0)) throw new Cancel(); const L = selLines(ids);
  const a = await needPoint('First reference point'); const b = await needPoint('Second reference point (spacing and direction)', { base: a, preview: p => { const out = [[a, p]]; for (let i = 1; i <= Math.min(n, 20); i++) out.push(...moved(L, new THREE.Matrix4().makeTranslation((p.x - a.x) * i, (p.y - a.y) * i, (p.z - a.z) * i))); return out; } });
  for (let i = 1; i <= n; i++) cloneIds(ids, new THREE.Matrix4().makeTranslation((b.x - a.x) * i, (b.y - a.y) * i, (b.z - a.z) * i)); }, ['arraylinear']);
def('Fillet', async () => {
  const ids = await getObjects('Select two lines to fillet', o => o.type === 'polyline' && o.pts.length === 2); if (ids.length !== 2) { log('Fillet needs exactly two straight lines.'); throw new Cancel(); }
  const r = await getNumber('Fillet radius', st.lastFil || 0.5); st.lastFil = r; const [l1, l2] = ids.map(byId), p1 = l1.pts.map(T), p2 = l2.pts.map(T);
  const d1 = p1[1].clone().sub(p1[0]), d2 = p2[1].clone().sub(p2[0]), n = d1.clone().cross(d2); if (n.length() < 1e-9) return log('The lines are parallel.', true); n.normalize();
  const tt = p2[0].clone().sub(p1[0]).cross(d2).dot(n) / d1.clone().cross(d2).dot(n), X = p1[0].clone().addScaledVector(d1, tt);
  const far = p => p[0].distanceTo(X) > p[1].distanceTo(X) ? p[0] : p[1], f1 = far(p1), f2 = far(p2), e1 = f1.clone().sub(X).normalize(), e2 = f2.clone().sub(X).normalize(), th = Math.acos(Math.max(-1, Math.min(1, e1.dot(e2))));
  const tl = r > 0 ? r / Math.tan(th / 2) : 0; if (tl > f1.distanceTo(X) || tl > f2.distanceTo(X)) return log('That radius is too large for these lines.', true);
  const t1 = X.clone().addScaledVector(e1, tl), t2 = X.clone().addScaledVector(e2, tl); l1.pts = [A(f1), A(t1)]; l2.pts = [A(f2), A(t2)]; touch(l1); touch(l2);
  if (r > 0) { const c = X.clone().addScaledVector(e1.clone().add(e2).normalize(), r / Math.sin(th / 2)), u = t1.clone().sub(c), nn = u.clone().cross(t2.clone().sub(c)).normalize(); addObj({ type: 'arc', c: A(c), u: A(u), v: A(nn.clone().cross(u)), a0: 0, a1: Math.PI - th, layer: l1.layer }); }
  setSel([]);
}, ['f']);
function segX(a, b, c, d) { // intersection of 3D segments a-b and c-d: parameter on a-b, or null
  const u = b.clone().sub(a), v = d.clone().sub(c), w = a.clone().sub(c), A_ = u.dot(u), B_ = u.dot(v), C_ = v.dot(v), D_ = u.dot(w), E_ = v.dot(w), den = A_ * C_ - B_ * B_; if (den < 1e-12) return null;
  const s = (B_ * E_ - C_ * D_) / den, t = (A_ * E_ - B_ * D_) / den; if (s < -1e-9 || s > 1 + 1e-9 || t < -1e-9 || t > 1 + 1e-9) return null;
  return a.clone().addScaledVector(u, s).distanceTo(c.clone().addScaledVector(v, t)) < 1e-4 ? Math.max(0, Math.min(1, s)) : null;
}
function trimOne(o, pick, cutSegs, strict) {
  if (o.type === 'spline') o = Object.assign({}, o, { type: 'polyline', pts: tess(o).L[0].pts.map(A), closed: false });
  if (o.type === 'polyline') {
    const p = o.pts.map(T), ns = p.length - (o.closed ? 0 : 1), xs = []; let sp = 0, bd = 1e9;
    for (let i = 0; i < ns; i++) { const a = p[i], b = p[(i + 1) % p.length], ab = b.clone().sub(a), t = Math.max(0, Math.min(1, pick.clone().sub(a).dot(ab) / ab.lengthSq())), dd = a.clone().addScaledVector(ab, t).distanceTo(pick); if (dd < bd) { bd = dd; sp = i + t; }
      cutSegs.forEach(s => { const x = segX(a, b, s[0], s[1]); if (x != null && !(strict && !o.closed && (i + x < 1e-6 || i + x > ns - 1e-6))) xs.push(i + x); }); }
    const at = s => { const i = Math.min(Math.floor(s), ns - 1), t = s - i; return p[i].clone().lerp(p[(i + 1) % p.length], t); };
    const sub = (s0, s1) => { const out = [at(s0)]; for (let i = Math.floor(s0) + 1; i < s1 - 1e-9; i++) out.push(p[i % p.length].clone()); out.push(at(s1)); return out.filter((q, i) => !i || q.distanceTo(out[i - 1]) > 1e-6); };
    const mk = pts => { if (pts.length > 1) addObj({ type: 'polyline', pts: pts.map(A), closed: false, layer: o.layer, name: o.name }); };
    if (o.closed) { const s = [...new Set(xs.map(x => r6(x % ns)))].sort((a, b) => a - b); if (s.length < 2) return false; let hi = s.find(x => x > sp + 1e-9), lo = [...s].reverse().find(x => x < sp - 1e-9); if (hi === undefined) hi = s[0] + ns; if (lo === undefined) lo = s[s.length - 1] - ns;
      const pts = [], S0 = hi, S1 = lo + ns, AT = s => at(((s % ns) + ns) % ns); pts.push(AT(S0)); for (let i = Math.floor(S0) + 1; i < S1 - 1e-9; i++) pts.push(p[i % p.length].clone()); pts.push(AT(S1)); mk(pts.filter((q, i) => !i || q.distanceTo(pts[i - 1]) > 1e-6)); }
    else { const lo = Math.max(-1, ...xs.filter(x => x < sp - 1e-9)), hi = Math.min(1e9, ...xs.filter(x => x > sp + 1e-9)); if (lo < 0 && hi > 1e8) return false; if (lo >= 0 && lo > 1e-9) mk(sub(0, lo)); if (hi < 1e8 && hi < ns - 1e-9) mk(sub(hi, ns)); }
    removeObj(o.id); return true;
  }
  if (o.type === 'circle' || o.type === 'arc') {
    const c = T(o.c), u = T(o.u), v = T(o.v), r2 = u.lengthSq(), loc = q => { const d = q.clone().sub(c); return [d.dot(u) / r2, d.dot(v) / r2]; }, TAU = Math.PI * 2, norm = a => ((a % TAU) + TAU) % TAU, as = [];
    cutSegs.forEach(s => { const [ax, ay] = loc(s[0]), [bx, by] = loc(s[1]), dx = bx - ax, dy = by - ay, qa = dx * dx + dy * dy, qb = 2 * (ax * dx + ay * dy), qc = ax * ax + ay * ay - 1, disc = qb * qb - 4 * qa * qc; if (qa < 1e-14 || disc < 0) return;
      [(-qb - Math.sqrt(disc)) / (2 * qa), (-qb + Math.sqrt(disc)) / (2 * qa)].forEach(t => { if (t >= -1e-9 && t <= 1 + 1e-9) as.push(norm(Math.atan2(ay + t * dy, ax + t * dx))); }); });
    const [px, py] = loc(pick); let ap = norm(Math.atan2(py, px));
    if (o.type === 'circle') { const s = [...new Set(as.map(r6))].sort((a, b) => a - b); if (s.length < 2) return false; let hi = s.find(x => x > ap), lo = [...s].reverse().find(x => x < ap); if (hi === undefined) hi = s[0] + TAU; if (lo === undefined) lo = s[s.length - 1] - TAU; addObj({ type: 'arc', c: o.c, u: o.u, v: o.v, a0: hi, a1: lo + TAU, layer: o.layer }); }
    else { const rel = a => { let x = norm(a - o.a0); return x; }, span = o.a1 - o.a0, s = as.map(rel).filter(x => x > 1e-9 && x < span - 1e-9), pr = Math.min(rel(ap), span), lo = Math.max(-1, ...s.filter(x => x < pr)), hi = Math.min(1e9, ...s.filter(x => x > pr)); if (lo < 0 && hi > 1e8) return false;
      if (lo > 0) addObj({ type: 'arc', c: o.c, u: o.u, v: o.v, a0: o.a0, a1: o.a0 + lo, layer: o.layer }); if (hi < 1e8) addObj({ type: 'arc', c: o.c, u: o.u, v: o.v, a0: o.a0 + hi, a1: o.a1, layer: o.layer }); }
    removeObj(o.id); return true;
  }
  return false;
}
const cutSegsOf = (cut, skip) => { const segs = []; cut.forEach(cid => { const c = byId(cid); if (!c || cid === skip) return; tess(c).L.forEach(l => { for (let i = 0; i < l.pts.length - 1; i++) segs.push([l.pts[i], l.pts[i + 1]]); if (l.closed) segs.push([l.pts[l.pts.length - 1], l.pts[0]]); }); }); return segs; };
// trims every piece the window touches. Cutting objects that were picked by hand are left alone, and all cuts are worked out from the drawing as it was before
function trimWindow([v, x0, y0, x1, y1], cut, picked) {
  const xa = Math.min(x0, x1), xb = Math.max(x0, x1), ya = Math.min(y0, y1), yb = Math.max(y0, y1), ids = windowPick(v, x0, y0, x1, y1, true).filter(id => !picked.has(id) && isCurve(byId(id))), segs = new Map(ids.map(id => [id, cutSegsOf(cut, id)]));
  const spot = o => { let best = null, run = []; const end = () => { if (run.length > 1) { const L = Math.hypot(run[run.length - 1].s.x - run[0].s.x, run[run.length - 1].s.y - run[0].s.y); if (L > 3 && (!best || L > best.L)) best = { L, p: run[Math.floor(run.length * 0.45)].p }; } run = []; };
    tess(o).L.forEach(l => { const q = l.pts.slice(); if (l.closed) q.push(l.pts[0]); for (let i = 0; i < q.length - 1; i++) { const a = toScreen(q[i], v), b = toScreen(q[i + 1], v), N = Math.max(2, Math.min(600, Math.ceil(Math.hypot(b.x - a.x, b.y - a.y) / 2))); for (let k = i ? 1 : 0; k <= N; k++) { const p = q[i].clone().lerp(q[i + 1], k / N), s = toScreen(p, v); if (s.x >= xa && s.x <= xb && s.y >= ya && s.y <= yb) run.push({ p, s }); else end(); } } end(); }); return best && best.p; };
  updateCam(v); let n = 0; ids.forEach(id => { const S = segs.get(id), todo = [id]; let hit = false; for (let g = 0; todo.length && g < 200; g++) { const o = byId(todo.pop()), p = o && spot(o); if (!p) continue; const before = doc.nextId; if (!trimOne(o, p, S, true)) continue; hit = true; doc.objects.filter(q => +q.id.slice(1) >= before).forEach(q => todo.push(q.id)); } if (hit) n++; });
  log(n ? `Trimmed ${n} curve${n > 1 ? 's' : ''}.` : ids.length ? 'The cutting objects do not cross those curves there.' : 'There are no curves to trim in that window.'); draw(); }
def('Trim', async () => {
  if (!sel.size) await ask({ kind: 'objects', prompt: 'Select cutting objects (Done with nothing selected uses everything)' });
  const picked = new Set(sel), cut = sel.size ? [...sel] : doc.objects.filter(shown).map(o => o.id); setSel([]);
  const touch = !matchMedia('(pointer: fine)').matches; let winTouch = false;
  for (;;) { const r = await getPoint(winTouch ? 'Drag a window across the parts to trim away' : touch ? 'Tap the part of a curve to trim away' : 'Click the part of a curve to trim away, or drag a window across several', { enter: true, win: true, winTouch, options: touch ? [`Window=${winTouch ? 'On' : 'Off'}`] : [] });
    if (r.opt) { winTouch = !winTouch; continue; } if (r.win) { trimWindow(r.win, cut, picked); continue; } if (!r.pt) return; const s = toScreen(r.pt, av), id = pickObject(av, s.x, s.y, 14), o = byId(id);
    if (!isCurve(o)) { log('Click on a line, polyline, arc or circle.'); continue; }
    const segs = []; cut.forEach(cid => { const c = byId(cid); if (!c || cid === id) return; tess(c).L.forEach(l => { for (let i = 0; i < l.pts.length - 1; i++) segs.push([l.pts[i], l.pts[i + 1]]); if (l.closed) segs.push([l.pts[l.pts.length - 1], l.pts[0]]); }); });
    if (!trimOne(o, r.pt, segs)) log('The cutting objects do not cross that curve there.'); draw(); }
}, ['tr']);
def('Hide', async () => { const ids = await getObjects('Select objects to hide'); ids.forEach(id => { byId(id).hidden = true; }); setSel([]); dirty = true; repaintAll(); });
def('Show', async () => { doc.objects.forEach(o => delete o.hidden); dirty = true; repaintAll(); });
def('Length', async () => { const ids = await getObjects('Select curves to measure', isCurve); let L = 0; ids.forEach(id => { tess(byId(id)).L.forEach(l => { for (let i = 0; i < l.pts.length - 1; i++) L += l.pts[i].distanceTo(l.pts[i + 1]); if (l.closed) L += l.pts[l.pts.length - 1].distanceTo(l.pts[0]); }); }); log(`Length = ${fmt(L)} (${r6(Math.round(L * 1000) / 1000)} in)`); });
def('Area', async () => { const ids = await getObjects('Select closed curves', o => o.type === 'circle' || (o.type === 'polyline' && o.closed)); let S = 0; ids.forEach(id => { const o = byId(id); if (o.type === 'circle') S += Math.PI * T(o.u).lengthSq(); else { const p = o.pts.map(T), n = V(); for (let i = 0; i < p.length; i++) n.add(p[i].clone().cross(p[(i + 1) % p.length])); S += n.length() / 2; } }); log(`Area = ${Math.round(S * 100) / 100} sq in (${Math.round(S / 144 * 100) / 100} sq ft)`); });

/* ---------- import: .3dm, .dxf, .stl, .obj ---------- */
function trisToObj(f, name) { return { type: 'mesh', data: putMesh(f instanceof Float32Array ? f : new Float32Array(f)), name }; }
function parseSTL(buf) {
  const dv = new DataView(buf), n = buf.byteLength >= 84 ? dv.getUint32(80, true) : 0;
  if (buf.byteLength === 84 + n * 50 && n > 0) { const f = new Float32Array(n * 9); for (let i = 0; i < n; i++) for (let k = 0; k < 9; k++) f[i * 9 + k] = dv.getFloat32(84 + i * 50 + 12 + k * 4, true); return f; }
  const txt = new TextDecoder().decode(buf), out = [], re = /vertex\s+([-\d.eE+]+)\s+([-\d.eE+]+)\s+([-\d.eE+]+)/g; let m; while ((m = re.exec(txt))) out.push(+m[1], +m[2], +m[3]); return new Float32Array(out.slice(0, out.length - out.length % 9));
}
function parseOBJ(txt) { const v = [], out = []; txt.split(/\r?\n/).forEach(l => { const p = l.trim().split(/\s+/); if (p[0] === 'v') v.push([+p[1], +p[2], +p[3]]); else if (p[0] === 'f') { const ix = p.slice(1).map(s => { const i = parseInt(s); return i < 0 ? v.length + i : i - 1; }); for (let i = 1; i < ix.length - 1; i++) [ix[0], ix[i], ix[i + 1]].forEach(j => { if (v[j]) out.push(...v[j]); }); } }); return new Float32Array(out.slice(0, out.length - out.length % 9)); }
function aci(i) { const base = { 1: '#ff0000', 2: '#ffff00', 3: '#00ff00', 4: '#00ffff', 5: '#0000ff', 6: '#ff00ff', 7: '#000000', 8: '#808080', 9: '#c0c0c0', 250: '#333333', 251: '#505050', 252: '#696969', 253: '#828282', 254: '#bebebe', 255: '#ffffff' }; i = Math.abs(i | 0); if (base[i]) return base[i]; if (i < 10 || i > 249) return '#000000';
  const c = new THREE.Color().setHSL(Math.floor((i - 10) / 10) * 15 / 360, i % 2 ? 0.5 : 1, [0.5, 0.42, 0.33, 0.25, 0.16][Math.floor((i % 10) / 2)]); return '#' + c.getHexString(); }
function bspline(ctrl, knots, p, w, N) { const n = ctrl.length, t0 = knots[p], t1 = knots[n], out = []; for (let s = 0; s <= N; s++) { let t = t0 + (t1 - t0) * s / N; if (s === N) t = t1 - 1e-9 * (t1 - t0); let k = p; while (k < n - 1 && knots[k + 1] <= t) k++; const d = [];
  for (let j = 0; j <= p; j++) { const c = ctrl[j + k - p], ww = w ? w[j + k - p] : 1; d.push([c[0] * ww, c[1] * ww, c[2] * ww, ww]); }
  for (let r = 1; r <= p; r++) for (let j = p; j >= r; j--) { const i = j + k - p, den = knots[i + p - r + 1] - knots[i], a = den ? (t - knots[i]) / den : 0; for (let q = 0; q < 4; q++) d[j][q] = (1 - a) * d[j - 1][q] + a * d[j][q]; }
  out.push([d[p][0] / d[p][3], d[p][1] / d[p][3], d[p][2] / d[p][3]]); } return out; }
function parseDXF(text) {
  const ln = text.split(/\r?\n/), recs = []; let sec = null, cur = null, units = 0;
  for (let i = 0; i + 1 < ln.length; i += 2) { const code = parseInt(ln[i]), val = ln[i + 1].trim();
    if (code === 0) { if (val === 'SECTION') { cur = null; sec = '?'; continue; } if (val === 'ENDSEC') { sec = null; cur = null; continue; } cur = { type: val, sec, c: [] }; recs.push(cur); continue; }
    if (sec === '?' && code === 2) { sec = val; continue; }
    if (sec === 'HEADER') { if (code === 9) cur = { hv: val }; else if (cur && cur.hv === '$INSUNITS' && code === 70) units = parseInt(val); continue; }
    if (cur) cur.c.push([code, val]); }
  const g = (e, code, d) => { const p = e.c.find(x => x[0] === code); return p ? parseFloat(p[1]) : d; }, gs = (e, code, d) => { const p = e.c.find(x => x[0] === code); return p ? p[1] : d; }, all = (e, code) => e.c.filter(x => x[0] === code).map(x => parseFloat(x[1]));
  const layers = {}, blocks = {}, top = []; let blk = null, poly = null;
  recs.forEach(e => { if (e.sec === 'TABLES') { if (e.type === 'LAYER') layers[gs(e, 2, '0')] = aci(g(e, 62, 7)); return; }
    if (e.type === 'BLOCK') { blk = { name: gs(e, 2, ''), base: [g(e, 10, 0), g(e, 20, 0), g(e, 30, 0)], ents: [] }; return; } if (e.type === 'ENDBLK') { if (blk) blocks[blk.name] = blk; blk = null; return; }
    if (e.sec !== 'ENTITIES' && e.sec !== 'BLOCKS') return; if (e.type === 'VERTEX') { if (poly) poly.verts.push(e); return; } if (e.type === 'SEQEND') { poly = null; return; }
    if (e.type === 'POLYLINE') { e.verts = []; poly = e; } (blk && e.sec === 'BLOCKS' ? blk.ents : top).push(e); });
  const bulgePts = (a, b, bg) => { const dx = b[0] - a[0], dy = b[1] - a[1], c = Math.hypot(dx, dy); if (!bg || c < 1e-12) return []; const th = 4 * Math.atan(bg), h = (c / 2) * (1 / bg - bg) / 2, cx = (a[0] + b[0]) / 2 - dy / c * h, cy = (a[1] + b[1]) / 2 + dx / c * h, r = Math.hypot(a[0] - cx, a[1] - cy), a0 = Math.atan2(a[1] - cy, a[0] - cx), n = Math.max(2, Math.ceil(Math.abs(th) / (Math.PI / 16))), out = []; for (let i = 1; i < n; i++) out.push([cx + r * Math.cos(a0 + th * i / n), cy + r * Math.sin(a0 + th * i / n), a[2]]); return out; };
  const withBulge = (vs, closed) => { const pts = []; vs.forEach((v, i) => { pts.push(v.p); const nx = vs[(i + 1) % vs.length]; if ((i < vs.length - 1 || closed) && v.b) pts.push(...bulgePts(v.p, nx.p, v.b)); }); return pts; };
  const faces = {};
  function conv(e, depth) {
    const lay = gs(e, 8, '0'), out = [], add = o => { o.layer = lay; out.push(o); }, zs = g(e, 230, 1) < 0 ? -1 : 1;
    switch (e.type) {
      case 'LINE': add({ type: 'polyline', closed: false, pts: [[g(e, 10, 0), g(e, 20, 0), g(e, 30, 0)], [g(e, 11, 0), g(e, 21, 0), g(e, 31, 0)]] }); break;
      case 'POINT': add({ type: 'point', p: [g(e, 10, 0), g(e, 20, 0), g(e, 30, 0)] }); break;
      case 'CIRCLE': { const r = g(e, 40, 1); add({ type: 'circle', c: [zs * g(e, 10, 0), g(e, 20, 0), g(e, 30, 0)], u: [r, 0, 0], v: [0, r, 0] }); break; }
      case 'ARC': { const r = g(e, 40, 1); let a0 = g(e, 50, 0) * Math.PI / 180, a1 = g(e, 51, 360) * Math.PI / 180; if (a1 <= a0) a1 += Math.PI * 2; add({ type: 'arc', c: [zs * g(e, 10, 0), g(e, 20, 0), g(e, 30, 0)], u: [zs * r, 0, 0], v: [0, r, 0], a0, a1 }); break; }
      case 'LWPOLYLINE': { const vs = [], z = g(e, 38, 0); e.c.forEach(([c, v]) => { if (c === 10) vs.push({ p: [parseFloat(v), 0, z], b: 0 }); else if (c === 20 && vs.length) vs[vs.length - 1].p[1] = parseFloat(v); else if (c === 42 && vs.length) vs[vs.length - 1].b = parseFloat(v); }); const closed = !!(g(e, 70, 0) & 1); if (vs.length > 1) add({ type: 'polyline', closed, pts: withBulge(vs, closed) }); break; }
      case 'POLYLINE': { const vs = (e.verts || []).map(v => ({ p: [g(v, 10, 0), g(v, 20, 0), g(v, 30, 0)], b: g(v, 42, 0) })), closed = !!(g(e, 70, 0) & 1); if (vs.length > 1) add({ type: 'polyline', closed, pts: withBulge(vs, closed) }); break; }
      case 'ELLIPSE': { const c = [g(e, 10, 0), g(e, 20, 0), g(e, 30, 0)], mx = g(e, 11, 1), my = g(e, 21, 0), ratio = g(e, 40, 1), t0 = g(e, 41, 0); let t1 = g(e, 42, Math.PI * 2); if (t1 <= t0) t1 += Math.PI * 2; const full = Math.abs(t1 - t0 - Math.PI * 2) < 1e-6, n = 72, pts = []; for (let i = 0; i < (full ? n : n + 1); i++) { const t = t0 + (t1 - t0) * i / n; pts.push([c[0] + mx * Math.cos(t) - my * ratio * Math.sin(t), c[1] + my * Math.cos(t) + mx * ratio * Math.sin(t), c[2]]); } add({ type: 'polyline', closed: full, pts }); break; }
      case 'SPLINE': { const xs = all(e, 10), ys = all(e, 20), z3 = all(e, 30), ctrl = xs.map((x, i) => [x, ys[i] || 0, z3[i] || 0]), knots = all(e, 40), p = g(e, 71, 3), w = all(e, 41); let pts;
        if (ctrl.length > p && knots.length === ctrl.length + p + 1) pts = bspline(ctrl, knots, p, w.length === ctrl.length ? w : null, Math.max(24, ctrl.length * 8)); else { const fx = all(e, 11), fy = all(e, 21), fz = all(e, 31); pts = fx.length > 1 ? fx.map((x, i) => [x, fy[i] || 0, fz[i] || 0]) : ctrl; }
        if (pts.length > 1) add({ type: 'polyline', closed: false, pts }); break; }
      case 'TEXT': case 'MTEXT': { let s = e.c.filter(x => x[0] === 3 || x[0] === 1).map(x => x[1]).join('').replace(/\\P/g, ' ').replace(/\\[A-Za-z][^;\\]*;/g, '').replace(/[{}]/g, '').trim(); const r = g(e, 50, 0) * Math.PI / 180; if (s) add({ type: 'text', p: [g(e, 10, 0), g(e, 20, 0), g(e, 30, 0)], s, h: g(e, 40, 1), x: [Math.cos(r), Math.sin(r), 0], y: [-Math.sin(r), Math.cos(r), 0] }); break; }
      case '3DFACE': { const q = [0, 1, 2, 3].map(i => [g(e, 10 + i, 0), g(e, 20 + i, 0), g(e, 30 + i, 0)]), f = faces[lay] = faces[lay] || []; f.push(...q[0], ...q[1], ...q[2]); if (T(q[2]).distanceTo(T(q[3])) > 1e-9) f.push(...q[0], ...q[2], ...q[3]); break; }
      case 'INSERT': case 'DIMENSION': { const b = blocks[gs(e, 2, '')]; if (!b || depth > 5) break; const ins = e.type === 'INSERT';
        const M = ins ? new THREE.Matrix4().makeTranslation(g(e, 10, 0), g(e, 20, 0), g(e, 30, 0)).multiply(new THREE.Matrix4().makeRotationZ(g(e, 50, 0) * Math.PI / 180)).multiply(new THREE.Matrix4().makeScale(g(e, 41, 1), g(e, 42, 1), g(e, 43, 1))).multiply(new THREE.Matrix4().makeTranslation(-b.base[0], -b.base[1], -b.base[2])) : new THREE.Matrix4();
        b.ents.forEach(c => conv(c, depth + 1).forEach(o => { xform(o, M); if (o.layer === '0') o.layer = lay; out.push(o); })); break; }
    }
    return out;
  }
  const objs = []; top.forEach(e => objs.push(...conv(e, 0))); Object.entries(faces).forEach(([lay, f]) => objs.push(Object.assign(trisToObj(f), { layer: lay })));
  return { objs, layers, scale: { 1: 1, 2: 12, 4: 1 / 25.4, 5: 1 / 2.54, 6: 39.3700787 }[units] || null };
}
let rhino = null;
function ensureRhino() { if (rhino) return Promise.resolve(rhino); return loadScript('./rhino3dm.min.js').then(() => window.rhino3dm({ locateFile: f => './' + f })).then(r => { rhino = r; return r; }); }
async function parse3dm(buf) {
  const rh = await ensureRhino(), f = rh.File3dm.fromByteArray(new Uint8Array(buf)); if (!f) throw new Error('not a readable Rhino file');
  const layers = {}, lname = [], ltab = f.layers(), n = ltab.count; for (let i = 0; i < n; i++) { const L = ltab.get(i), c = L.color || { r: 0, g: 0, b: 0 }; lname[i] = L.name || 'Layer ' + i; layers[lname[i]] = '#' + new THREE.Color(c.r / 255, c.g / 255, c.b / 255).getHexString(); }
  const US = rh.UnitSystem, us = f.settings().modelUnitSystem, scale = us === US.Millimeters ? 1 / 25.4 : us === US.Centimeters ? 1 / 2.54 : us === US.Meters ? 39.3700787 : us === US.Feet ? 12 : 1;
  const P = a => Array.isArray(a) ? [a[0], a[1], a[2]] : [a.x || 0, a.y || 0, a.z || 0], objs = [], skipped = {}, tab = f.objects(), byGuid = {}, idefs = f.instanceDefinitions();
  for (let i = 0; i < tab.count; i++) { const ob = tab.get(i); try { byGuid[ob.attributes().id] = ob; } catch (e) {} }
  const meshF = m => { if (!m) return null; const j = m.toThreejsJSON(), pos = j.data.attributes.position.array, ix = j.data.index ? j.data.index.array : null, out = []; if (ix) for (let k = 0; k < ix.length; k++) out.push(pos[ix[k] * 3], pos[ix[k] * 3 + 1], pos[ix[k] * 3 + 2]); else out.push(...pos); return out; };
  function geo(ob, depth) {
    const g = ob.geometry(), a = ob.attributes(), lay = lname[a.layerIndex] || 'Default', out = [], add = o => { o.layer = lay; if (a.name) o.name = a.name; out.push(o); }, OT = rh.ObjectType, t = g.objectType;
    if (t === OT.Point) add({ type: 'point', p: P(g.location) });
    else if (t === OT.Curve) { const d = g.domain, t0 = d[0], t1 = d[1], at = s => P(g.pointAt(t0 + (t1 - t0) * s));
      if (g.pointCount !== undefined && typeof g.point === 'function') { const pts = []; for (let k = 0; k < g.pointCount; k++) pts.push(P(g.point(k))); const cl = pts.length > 3 && T(pts[0]).distanceTo(T(pts[pts.length - 1])) < 1e-6; add({ type: 'polyline', closed: cl, pts: cl ? pts.slice(0, -1) : pts }); }
      else if (g.isLinear(1e-6)) add({ type: 'polyline', closed: false, pts: [at(0), at(1)] });
      else if (g.isCircle(1e-6) && g.isClosed) { const p0 = T(at(0)), p1 = T(at(1 / 3)), p2 = T(at(2 / 3)), ab = p1.clone().sub(p0), ac = p2.clone().sub(p0), nn = ab.clone().cross(ac), c = p0.clone().add(nn.clone().cross(ab).multiplyScalar(ac.lengthSq()).add(ac.clone().cross(nn).multiplyScalar(ab.lengthSq())).divideScalar(2 * nn.lengthSq())), u = p0.clone().sub(c); add({ type: 'circle', c: A(c), u: A(u), v: A(nn.normalize().cross(u)) }); }
      else { const N = g.isPolyline() ? 400 : 96, pts = []; for (let k = 0; k <= N; k++) pts.push(at(k / N)); const cl = !!g.isClosed; add({ type: 'polyline', closed: cl, pts: cl ? pts.slice(0, -1) : pts }); } }
    else if (t === OT.Mesh) { const m = meshF(g); if (m && m.length) add(trisToObj(m)); }
    else if (t === OT.Brep) { const all = [], fl = g.faces(); for (let k = 0; k < fl.count; k++) { const m = meshF(fl.get(k).getMesh(rh.MeshType.Any)); if (m) all.push(...m); } if (all.length) add(trisToObj(all)); else skipped['surfaces saved without a display mesh'] = (skipped['surfaces saved without a display mesh'] || 0) + 1; }
    else if (t === OT.Extrusion) { const straight = () => { try { if (g.profileCount !== 1 || !g.isCappedAtBottom || !g.isCappedAtTop || g.isMiteredAtStart || g.isMiteredAtEnd) return null; const c = g.profile3d(0, 0), a0 = T(P(g.pathStart)), a1 = T(P(g.pathEnd)), pts = [], poly = typeof c.point === 'function' && c.pointCount > 3; if (poly) for (let k = 0; k < c.pointCount; k++) pts.push(P(c.point(k))); else { const d = c.domain; for (let k = 0; k <= 64; k++) pts.push(P(c.pointAt(d[0] + (d[1] - d[0]) * k / 64))); }
        if (T(pts[0]).distanceTo(T(pts[pts.length - 1])) > 1e-6) return null; pts.pop(); const o = { type: 'extrusion', pts, dir: A(a1.sub(a0)) }; if (!poly) o.smooth = true; return pts.length > 2 ? o : null; } catch (e) { return null; } }; const ex = straight(); if (ex) { add(ex); return out; } const m = meshF(g.getMesh(rh.MeshType.Any)); if (m && m.length) add(trisToObj(m)); else skipped['surfaces saved without a display mesh'] = (skipped['surfaces saved without a display mesh'] || 0) + 1; }
    else if (t === OT.PointSet) { let f = null; try { f = Array.from(g.toThreejsJSON().data.attributes.position.array); } catch (e) { try { const pp = g.getPoints(); f = []; for (let k = 0; k < pp.length; k++) f.push(...P(pp[k])); } catch (e2) {} } if (f && f.length >= 3) add(makeCloud(f)); else skipped['point clouds that could not be read'] = (skipped['point clouds that could not be read'] || 0) + 1; }
    else if (t === OT.InstanceReference && depth < 6) { const idef = idefs.findId(g.parentIdefId), M = new THREE.Matrix4().fromArray(g.xform.toFloatArray(false)); if (idef) idef.getObjectIds().forEach(id => { const c = byGuid[id]; if (c) geo(c, depth + 1).forEach(o => { xform(o, M); out.push(o); }); }); }
    else { const nm = Object.keys(OT).find(k => OT[k] === t) || 'other'; skipped[nm] = (skipped[nm] || 0) + 1; }
    return out;
  }
  for (let i = 0; i < tab.count; i++) { const ob = tab.get(i); let isDef = false; try { isDef = ob.attributes().mode === rh.ObjectMode.InstanceDefinitionObject; } catch (e) {} if (isDef) continue; try { objs.push(...geo(ob, 0)); } catch (e) { skipped.unreadable = (skipped.unreadable || 0) + 1; } }
  return { objs, layers, scale, skipped };
}
let pendingFiles = [];
def('ImportPointCloud', async () => { st.wantCloud = true; const f = $('#openfile'); if (matchMedia('(pointer: fine)').matches) f.accept = '.e57,.rcp,.rcs,.las,.xyz,.pts,.asc,.csv,.txt,.ply'; log('Pick a scan: e57, las, ply, xyz, pts, asc, csv or txt.'); f.click(); }, ['importcloud', 'pointcloudimport', 'ipc']); CMD.importpointcloud.quiet = true;
def('Import', async () => { st.wantCloud = st.opening = false; const f = $('#openfile'); f.accept = ''; f.multiple = true; f.click(); }, ['insert']); CMD.import.quiet = true;
def('Open', async () => { st.wantCloud = false; st.opening = true; const f = $('#openfile'); f.accept = ''; f.multiple = false; f.click(); }); CMD.open.quiet = true;
let savedDoc = null; // the drawing as it was last saved or opened
const unsaved = () => doc.objects.length > 0 && hist[hi] !== savedDoc;
// Open puts the file in place of the current drawing. Import adds it to the current drawing
def('OpenFiles', async () => { const files = pendingFiles.slice(0, 1); if (!files.length) return;
  if (unsaved()) { const r = await ask({ kind: 'option', prompt: `Save changes to ${docName} before opening ${files[0].name}?`, options: ['Save', 'Discard'] }); if (r.opt === 'Save' && !(await CMD.save.fn())) { log('Nothing was opened.'); return; } }
  const old = JSON.stringify(doc), nm = docName, fl = docFile; doc = newDoc(); sel.clear(); rebuildAll(); pendingFiles = files; st.replacing = true; try { await CMD.importfiles.fn(); } finally { st.replacing = false; if (!doc.objects.length) { doc = JSON.parse(old); docName = nm; docFile = fl; rebuildAll(); refreshPanels(); dirty = false; log('The drawing that was open is still here.'); } }
  if (JSON.stringify(doc) === old) return; docName = files[0].name.replace(/\.[^.]+$/, ''); docFile = null; dirty = true; commit(); savedDoc = hist[hi]; log(`Opened ${files[0].name}. Undo brings the last drawing back.`); }); CMD.openfiles.quiet = true;
// adds another saved drawing to this one, with new ids so nothing collides
function mergeDoc(d) { d = adopt(d); const G = {}, S = {}; d.layers.forEach(l => { if (!doc.layers.some(q => q.name === l.name)) doc.layers.push(Object.assign({}, l)); }); Object.entries(d.groups || {}).forEach(([k, g]) => { let n = k; while (doc.groups[n]) n = 'g' + (doc.nextId++); G[k] = n; doc.groups[n] = g; }); Object.entries(d.blocks || {}).forEach(([k, b]) => { doc.blocks = doc.blocks || {}; if (!doc.blocks[k]) doc.blocks[k] = b; }); (d.styles || []).forEach(x => { if (Array.isArray(doc.styles) && !doc.styles.some(q => q.id === x.id)) doc.styles.push(x); });
  const ids = d.objects.map(o => { const c = JSON.parse(JSON.stringify(o)); delete c.hist; if (c.group) c.group = G[c.group] || undefined; return addObj(c).id; }); refreshLayers(); return ids; }
def('ImportFiles', async () => {
  const files = pendingFiles; pendingFiles = [];
  for (const f of files) {
    const ext = (f.name.split('.').pop() || '').toLowerCase(); let res;
    try {
      if (ext === 'json') { const d = JSON.parse(await f.text()); if (!d || !Array.isArray(d.objects) || !Array.isArray(d.layers)) throw new Error('not a drawing saved from this program'); if (!st.replacing) { const ids = mergeDoc(d); setSel(ids); dirty = true; commit(); zoomExtents(); log(`Imported ${f.name}: ${ids.length} objects added to this drawing.`); continue; } doc = adopt(d); docName = f.name.replace(/\.[^.]+$/, ''); docFile = null; sel.clear(); rebuildAll(); dirty = true; commit(); zoomExtents(); log(`Opened ${f.name}.`); continue; }
      else if (ext === 'stl') res = { objs: [trisToObj(parseSTL(await f.arrayBuffer()), f.name.replace(/\.\w+$/, ''))] };
      else if (ext === 'obj') res = { objs: [trisToObj(parseOBJ(await f.text()), f.name.replace(/\.\w+$/, ''))] };
      else if (ext === 'dxf') res = parseDXF(await f.text());
      else if (['xyz', 'pts', 'asc', 'csv', 'txt'].includes(ext)) { log('Reading points…'); res = await parsePoints(f, f.name.replace(/\.\w+$/, ''), ext); }
      else if (ext === 'ply') { const r = parsePLY(await f.arrayBuffer()); res = { objs: [r.mesh ? trisToObj(r.mesh, f.name.replace(/\.\w+$/, '')) : makeCloud(r.pos, r.col, f.name.replace(/\.\w+$/, ''))] }; }
      else if (ext === 'las') { log('Reading LAS scan…'); res = await parseLAS(f, f.name.replace(/\.\w+$/, '')); }
      else if (ext === 'e57') { log('Reading E57 scan…'); res = await parseE57(f, f.name.replace(/\.\w+$/, '')); }
      else if (ext === 'rcp' || ext === 'rcs') { log(`${f.name}: ReCap files are in Autodesk's own closed format, so only Autodesk programs can open them.${ext === 'rcp' ? ' An .rcp is also only an index. The points are in the .rcs files beside it.' : ''} In ReCap, open the project, export it as E57 or PTS, then import that file here.`, true); continue; }
      else if (ext === 'laz') { log(`${f.name}: compressed LAZ cannot be read yet. Save it as LAS or E57 and import that.`, true); continue; }
      else if (ext === '3dm') { log('Reading Rhino file…'); res = await parse3dm(await f.arrayBuffer()); }
      else if (ext === 'step' || ext === 'stp') { log('Reading STEP file…'); res = await parseOcct(await f.arrayBuffer(), 'step', f.name.replace(/\.\w+$/, '')); }
      else if (ext === 'igs' || ext === 'iges') { log('Reading IGES file…'); res = await parseOcct(await f.arrayBuffer(), 'iges', f.name.replace(/\.\w+$/, '')); }
      else if (ext === 'dwg') { log(`${f.name}: DWG files cannot be read yet. In AutoCAD or Rhino, save it as DXF and import that.`, true); continue; }
      else { log(`${f.name}: this file type cannot be read yet. Supported: 3dm, step, iges, dxf, stl, obj, ply, e57, las, and point files (xyz, pts, csv, txt).`, true); continue; }
    } catch (e) { if (e instanceof Cancel) throw e; showPrompt(); log(e && e.name === 'NotReadableError' ? `${f.name} could not be read: ${f.size > 1.9e9 ? 'this file type cannot be loaded at that size (' + (f.size / 1e9).toFixed(1) + ' GB). Export it as PTS, LAS or E57, which are read in pieces' : 'the computer did not let the browser read it. If it is open in another program, close it there. If it is in OneDrive or Dropbox, copy it to a normal folder first'}.` : `${f.name} could not be read: ${e.message || e}`, true); continue; }
    res.objs = res.objs.filter(o => (o.type !== 'mesh' && o.type !== 'cloud') || (MESH.get(o.data) || []).length >= (o.type === 'mesh' ? 9 : 3)); if (!res.objs.length) { log(`${f.name}: nothing readable was found in the file.`, true); continue; }
    let sc = res.scale; if (sc == null) { const r = await ask({ kind: 'option', prompt: `${f.name} does not say its units. Which are they?`, options: ['Inches', 'Millimeters'], enter: true }); sc = r.opt === 'Millimeters' ? 1 / 25.4 : 1; }
    Object.entries(res.layers || {}).forEach(([n, c]) => { if (!doc.layers.some(l => l.name === n)) ensureLayer(n === '0' ? 'Layer 0' : n, c); });
    const S = new THREE.Matrix4().makeScale(sc, sc, sc), ids = res.objs.map(o => { if (o.layer === '0') o.layer = 'Layer 0'; if (o.layer && !doc.layers.some(l => l.name === o.layer)) ensureLayer(o.layer); if (sc !== 1) xform(o, S); return addObj(o).id; });
    setSel(ids); zoomExtents(); const b = bboxOf(ids).getSize(V()), sk = Object.entries(res.skipped || {}).map(([k, v]) => `${v} ${k}`).join(', ');
    log(`Imported ${f.name}: ${ids.length} object${ids.length > 1 ? 's' : ''}, ${fmt(b.x)} × ${fmt(b.y)} × ${fmt(b.z)}.` + (sk ? ` Skipped: ${sk}.` : '')); commit();
  }
}); CMD.importfiles.quiet = true;
$('#openfile').onchange = e => { pendingFiles = [...e.target.files]; e.target.value = ''; if (pendingFiles.length && st.opening) { st.opening = false; run('OpenFiles'); } else if (pendingFiles.length) run('ImportFiles').then(() => { if (!st.wantCloud) return; st.wantCloud = false; const cl = lastIds.filter(id => byId(id) && byId(id).type === 'cloud'); if (!cl.length) { if (lastIds.length) log('That file has no point cloud in it. It was opened as a normal drawing.'); return; } setSel(cl); zoomExtents(cl); log('Point cloud ready. Use the Point Cloud tools to crop, slice, thin or colour it. Object snap Point picks single scan points.'); }); };
viewsEl.addEventListener('dragover', e => e.preventDefault());
viewsEl.addEventListener('drop', e => { e.preventDefault(); pendingFiles = [...(e.dataTransfer ? e.dataTransfer.files : [])]; if (pendingFiles.length) run('DropFiles'); });
def('DropFiles', async () => { const r = doc.objects.length ? await ask({ kind: 'option', prompt: `${pendingFiles[0].name}: open it in place of this drawing, or import it into this drawing?`, options: ['Import', 'Open'], enter: true }) : { opt: 'Open' }; return CMD[r.opt === 'Open' ? 'openfiles' : 'importfiles'].fn(); }); CMD.dropfiles.quiet = true;

/* ---------- size fields, height picking, more commands ---------- */
const sizesEl = $('#sizes');
function showSizes(fields) {
  sizesEl.textContent = ''; const t = document.createElement('span'); t.textContent = 'Sizes'; sizesEl.appendChild(t);
  fields.forEach(([k, label]) => { const l = document.createElement('label'); l.textContent = label; const i = document.createElement('input'); i.type = 'text'; i.id = 'sz-' + k; i.autocomplete = 'off'; i.setAttribute('autocapitalize', 'off'); i.addEventListener('keydown', e => { if (e.key === 'Enter') { e.preventDefault(); i.blur(); if (req && req.enter) submit(''); } }); l.appendChild(i); sizesEl.appendChild(l); });
  sizesEl.hidden = false;
  return { get() { const o = {}; fields.forEach(([k]) => { const el = $('#sz-' + k), n = el ? parseLen(el.value) : NaN; if (!isNaN(n)) o[k] = n; }); return o; } };
}
function hideSizes() { sizesEl.hidden = true; sizesEl.textContent = ''; }
async function getHeight(prompt, o, n, def, prev, F, key) {
  const r = await getPoint(`${prompt} <${fmt(def)}> (type it or drag)`, { axis: { o, d: n }, num: true, enter: true, okLabel: 'OK', preview: p => prev(p.clone().sub(o).dot(n)) });
  if (r.num != null) return r.num; if (r.pt) return r.pt.clone().sub(o).dot(n); const v = F ? F.get()[key] : null; return v != null ? v : def;
}
// second point of a shape: tap it, or use the typed sizes
async function secondPt(prompt, a, F, ok, far, preview) { if (ok(F.get())) return far(a, F.get()); const r = await getPoint(prompt, { base: a, enter: true, okLabel: 'Use typed sizes', preview }); if (r.pt) return r.pt; if (ok(F.get())) return far(a, F.get()); log('Type the sizes in the boxes first, or tap a point.'); throw new Cancel(); }
const boxLines = (b, d) => { const t = b.map(p => p.clone().add(d)); return [{ pts: b, closed: true }, { pts: t, closed: true }, ...b.map((p, i) => [p, t[i]])]; };
const centroid = pts => pts.reduce((s, p) => s.add(p), V()).multiplyScalar(1 / pts.length);
function chainPts(list) { const near = (a, b) => a.distanceTo(b) < 1e-3, ch = list.map(c => ({ pts: c.pts.slice(), layer: c.layer })); let merged = true;
  while (merged) { merged = false; outer: for (let i = 0; i < ch.length; i++) for (let j = i + 1; j < ch.length; j++) { const a = ch[i].pts, b = ch[j].pts; let r = null;
    if (near(a[a.length - 1], b[0])) r = a.concat(b.slice(1)); else if (near(a[a.length - 1], b[b.length - 1])) r = a.concat(b.slice().reverse().slice(1)); else if (near(a[0], b[b.length - 1])) r = b.concat(a.slice(1)); else if (near(a[0], b[0])) r = b.slice().reverse().concat(a.slice(1));
    if (r) { ch[i].pts = r; ch.splice(j, 1); merged = true; break outer; } } }
  ch.forEach(c => { if (c.pts.length > 3 && near(c.pts[0], c.pts[c.pts.length - 1])) { c.pts.pop(); c.closed = true; } }); return ch; }

def('Line', async () => { const cp = cpx(), F = showSizes([['Len', 'Length'], ['Ang', 'Angle°']]), ok = v => v.Len > 0, far = (a, v) => a.clone().addScaledVector(cp.x, v.Len * Math.cos((v.Ang || 0) * Math.PI / 180)).addScaledVector(cp.y, v.Len * Math.sin((v.Ang || 0) * Math.PI / 180));
  const a = await needPoint('Start of line', { preview: p => ok(F.get()) ? [[p, far(p, F.get())]] : [] }); const b = await secondPt('End of line', a, F, ok, far, p => [[a, p]]); addObj({ type: 'polyline', pts: [A(a), A(b)], closed: false }); }, ['l']);
function circle3(p0, p1, p2) { const ab = p1.clone().sub(p0), ac = p2.clone().sub(p0), nn = ab.clone().cross(ac); if (nn.lengthSq() < 1e-12) return null; const c = p0.clone().add(nn.clone().cross(ab).multiplyScalar(ac.lengthSq()).add(ac.clone().cross(nn).multiplyScalar(ab.lengthSq())).divideScalar(2 * nn.lengthSq())); return { c, n: nn.normalize() }; }
def('Cylinder', async () => { const cp = cpx(), F = showSizes([['R', 'Radius'], ['H', 'Height']]); const c = await needPoint('Center of base', { preview: p => F.get().R > 0 ? [circlePrev(p, F.get().R, cp)] : [] }); let R = F.get().R;
  if (!R) { const r = await getPoint('Radius', { base: c, num: true, enter: true, okLabel: 'Use typed sizes', preview: p => [circlePrev(c, p.distanceTo(c), cp)] }); R = r.num != null ? r.num : r.pt ? r.pt.distanceTo(c) : F.get().R; } if (!(R > 0)) throw new Cancel();
  const base = arcPts(circleObj(c, R, cp)); let h = F.get().H; if (!h) h = await getHeight('Height', c, cp.n, st.lastH, x => boxLines(base.filter((p, i) => i % 8 === 0), cp.n.clone().multiplyScalar(x)).concat([{ pts: base, closed: true }]), F, 'H'); if (!h) throw new Cancel(); st.lastH = Math.abs(h);
  setSel([addObj({ type: 'extrusion', smooth: true, pts: base.map(A), dir: A(cp.n.clone().multiplyScalar(h)) }).id]); }, ['cyl']);
def('ExtrudeCrv', async () => {
  const ids = await getObjects('Select curves to extrude, then Done', isCurve), cp = cpx(), F = showSizes([['Dist', 'Distance']]), profs = [], open = [];
  ids.forEach(id => { const o = byId(id); if (o.type === 'circle') profs.push({ pts: arcPts(o), smooth: true, layer: o.layer, src: id }); else if (o.type === 'polyline' && o.closed && o.pts.length > 2) profs.push({ pts: o.pts.map(T), layer: o.layer, src: id }); else open.push({ pts: o.type === 'polyline' ? o.pts.map(T) : tess(o).L[0].pts.map(q => q.clone()), layer: o.layer }); });
  chainPts(open).forEach(c => profs.push(c.closed && c.pts.length > 2 ? c : Object.assign(c, { wall: true }))); // loose lines that meet end to end make one closed shape
  profs.forEach(p => { let n = p.pts.length > 2 ? newell(p.pts) : V(); if (n.lengthSq() < 0.5) n = cp.n.clone(); const big = [n.x, n.y, n.z].reduce((m, x) => Math.abs(x) > Math.abs(m) ? x : m, 0); if (big < 0) n.negate(); p.n = n; });
  const h = await getHeight('Extrusion distance', centroid(profs[0].pts), profs[0].n, st.lastH, x => profs.flatMap(p => { const d = p.n.clone().multiplyScalar(x), t = p.pts.map(q => q.clone().add(d)); return [{ pts: t, closed: !p.wall }, ...p.pts.filter((q, i) => !p.smooth || i % 8 === 0).map(q => [q, q.clone().add(d)])]; }), F, 'Dist');
  if (!h) throw new Cancel(); st.lastH = Math.abs(h); let walls = 0;
  const out = profs.map(p => { const d = p.n.clone().multiplyScalar(h); if (!p.wall) { const e = addObj({ type: 'extrusion', smooth: !!p.smooth, pts: p.pts.map(A), dir: A(d), layer: p.layer }); if (st.history && p.src) { e.hist = { src: p.src, kind: 'extrude' }; histAny = true; } return e.id; }
    walls++; const f = []; for (let i = 0; i < p.pts.length - 1; i++) { const a = p.pts[i], b = p.pts[i + 1], a2 = a.clone().add(d), b2 = b.clone().add(d); [a, b, b2, a, b2, a2].forEach(q => f.push(q.x, q.y, q.z)); } return addObj({ type: 'mesh', data: putMesh(new Float32Array(f)), name: 'Surface', layer: p.layer }).id; });
  let gone = ''; if (st.opt.extDel) { if (st.history) gone = ' The curves were kept, because Record History needs them.'; else { ids.forEach(removeObj); gone = ids.length > 1 ? ' The original curves were deleted.' : ' The original curve was deleted.'; } }
  setSel(out); log(`Extruded ${out.length} shape${out.length > 1 ? 's' : ''} by ${fmt(h)}.` + gone + (walls ? ' Open curves became surfaces, not solids. Close the shape (Join, or Polyline with Close) to get a solid.' : ''));
}, ['extrude', 'ext']);

def('Polygon', async () => { const cp = cpx(), c = await needPoint('Center of polygon'); const n = Math.round(await getNumber('Number of sides', st.polyN || 6, { plain: true })); if (!(n >= 3)) throw new Cancel(); st.polyN = n;
  const mk = p => { const d = p.clone().sub(c), r = d.length(), a0 = Math.atan2(d.dot(cp.y), d.dot(cp.x)), pts = []; for (let i = 0; i < n; i++) { const a = a0 + i * Math.PI * 2 / n; pts.push(c.clone().addScaledVector(cp.x, r * Math.cos(a)).addScaledVector(cp.y, r * Math.sin(a))); } return pts; };
  const r = await getPoint('Corner of polygon (or type the radius)', { base: c, num: true, preview: p => [{ pts: mk(p), closed: true }] }); const p = r.pt || c.clone().addScaledVector(cp.x, r.num); addObj({ type: 'polyline', pts: mk(p).map(A), closed: true }); });
def('Ellipse', async () => { const cp = cpx(), c = await needPoint('Center of ellipse'), a = await needPoint('End of first axis', { base: c, preview: p => [[c, p]] }), u = a.clone().sub(c), vd = cp.n.clone().cross(u).normalize();
  const mk = r => { const pts = []; for (let i = 0; i < 72; i++) { const t = i * Math.PI / 36; pts.push(c.clone().addScaledVector(u, Math.cos(t)).addScaledVector(vd, r * Math.sin(t))); } return pts; };
  const r = await getPoint('End of second axis (or type its half length)', { base: c, num: true, preview: p => [{ pts: mk(Math.abs(p.clone().sub(c).dot(vd))), closed: true }] }); const rr = r.num != null ? r.num : Math.abs(r.pt.clone().sub(c).dot(vd)); if (!(rr > 0)) throw new Cancel(); addObj({ type: 'polyline', pts: mk(rr).map(A), closed: true }); });
def('Arc3Pt', async () => { const a = await needPoint('Start of arc'), b = await needPoint('End of arc', { base: a, preview: p => [[a, p]] });
  const mk = m => { const k = circle3(a, m, b); if (!k) return null; const u = a.clone().sub(k.c); let n = k.n, v = n.clone().cross(u); const ang = q => { const d = q.clone().sub(k.c); let x = Math.atan2(d.dot(v), d.dot(u)); if (x <= 1e-9) x += Math.PI * 2; return x; }; if (ang(m) > ang(b)) { v.negate(); } return { type: 'arc', c: A(k.c), u: A(u), v: A(v), a0: 0, a1: ang(b) }; };
  const m = await needPoint('Point on arc', { preview: p => { const o = mk(p); return o ? [arcPts(o)] : []; } }), o = mk(m); if (!o) throw new Cancel(); addObj(o); }, ['arc3']);
def('Chamfer', async () => {
  const ids = await getObjects('Select two lines to chamfer', o => o.type === 'polyline' && o.pts.length === 2); if (ids.length !== 2) { log('Chamfer needs exactly two straight lines.'); throw new Cancel(); }
  const dch = await getNumber('Chamfer distance', st.lastCh || 0.5); st.lastCh = dch; const [l1, l2] = ids.map(byId), p1 = l1.pts.map(T), p2 = l2.pts.map(T), d1 = p1[1].clone().sub(p1[0]), d2 = p2[1].clone().sub(p2[0]), n = d1.clone().cross(d2); if (n.length() < 1e-9) return log('The lines are parallel.', true); n.normalize();
  const tt = p2[0].clone().sub(p1[0]).cross(d2).dot(n) / d1.clone().cross(d2).dot(n), X = p1[0].clone().addScaledVector(d1, tt), far = p => p[0].distanceTo(X) > p[1].distanceTo(X) ? p[0] : p[1], f1 = far(p1), f2 = far(p2);
  if (dch > f1.distanceTo(X) || dch > f2.distanceTo(X)) return log('That distance is too large for these lines.', true); const t1 = X.clone().addScaledVector(f1.clone().sub(X).normalize(), dch), t2 = X.clone().addScaledVector(f2.clone().sub(X).normalize(), dch);
  l1.pts = [A(f1), A(t1)]; l2.pts = [A(f2), A(t2)]; touch(l1); touch(l2); if (dch > 0) addObj({ type: 'polyline', pts: [A(t1), A(t2)], closed: false, layer: l1.layer }); setSel([]); });
def('Extend', async () => { for (;;) { const r = await getPoint('Tap near the end of a line to extend it to the next curve', { enter: true }); if (!r.pt) return; const s = toScreen(r.pt, av), id = pickObject(av, s.x, s.y, 16), o = byId(id); if (!o || o.type !== 'polyline' || o.closed) { log('Tap an open line or polyline.'); continue; }
  const p = o.pts.map(T), atEnd = r.pt.distanceTo(p[p.length - 1]) < r.pt.distanceTo(p[0]), e = atEnd ? p[p.length - 1] : p[0], prev = atEnd ? p[p.length - 2] : p[1], d = e.clone().sub(prev).normalize(), far = e.clone().addScaledVector(d, 1e4); let best = null;
  doc.objects.forEach(c => { if (c.id === id || !shown(c)) return; tess(c).L.forEach(l => { const n = l.pts.length - (l.closed ? 0 : 1); for (let i = 0; i < n; i++) { const x = segX(e, far, l.pts[i], l.pts[(i + 1) % l.pts.length]); if (x != null && x * 1e4 > 1e-5 && (best == null || x < best)) best = x; } }); });
  if (best == null) { log('Nothing to extend to in that direction.'); continue; } const np = A(e.clone().addScaledVector(d, best * 1e4)); if (atEnd) o.pts[o.pts.length - 1] = np; else o.pts[0] = np; touch(o); draw(); } });
function splitOne(o, cutSegs) {
  if (o.type === 'spline') o = Object.assign({}, o, { type: 'polyline', pts: tess(o).L[0].pts.map(A), closed: false });
  if (o.type === 'polyline') { const p = o.pts.map(T), ns = p.length - (o.closed ? 0 : 1); let xs = []; for (let i = 0; i < ns; i++) cutSegs.forEach(s => { const x = segX(p[i], p[(i + 1) % p.length], s[0], s[1]); if (x != null) xs.push(r6(i + x)); });
    xs = [...new Set(xs)].filter(x => o.closed || (x > 1e-6 && x < ns - 1e-6)).sort((a, b) => a - b); if (xs.length < (o.closed ? 2 : 1)) return false;
    const at = s => { s = ((s % ns) + ns) % ns || (o.closed ? 0 : s); const i = Math.min(Math.floor(s), ns - 1); return p[i].clone().lerp(p[(i + 1) % p.length], s - i); }, piece = (s0, s1) => { const out = [s0 >= ns && !o.closed ? p[p.length - 1].clone() : at(s0)]; for (let i = Math.floor(s0) + 1; i < s1 - 1e-9; i++) out.push(p[i % p.length].clone()); out.push(!o.closed && s1 >= ns ? p[p.length - 1].clone() : at(s1)); const f = out.filter((q, i) => !i || q.distanceTo(out[i - 1]) > 1e-6); if (f.length > 1) addObj({ type: 'polyline', pts: f.map(A), closed: false, layer: o.layer }); };
    const b = o.closed ? xs.concat([xs[0] + ns]) : [0].concat(xs, [ns]); for (let i = 0; i < b.length - 1; i++) piece(b[i], b[i + 1]); removeObj(o.id); return true; }
  const c = T(o.c), u = T(o.u), v = T(o.v), r2 = u.lengthSq(), loc = q => { const d = q.clone().sub(c); return [d.dot(u) / r2, d.dot(v) / r2]; }, TAU = Math.PI * 2, norm = a => ((a % TAU) + TAU) % TAU; let as = [];
  cutSegs.forEach(s => { const [ax, ay] = loc(s[0]), [bx, by] = loc(s[1]), dx = bx - ax, dy = by - ay, qa = dx * dx + dy * dy, qb = 2 * (ax * dx + ay * dy), qc = ax * ax + ay * ay - 1, disc = qb * qb - 4 * qa * qc; if (qa < 1e-14 || disc < 0) return; [(-qb - Math.sqrt(disc)) / (2 * qa), (-qb + Math.sqrt(disc)) / (2 * qa)].forEach(t => { if (t >= -1e-9 && t <= 1 + 1e-9) as.push(norm(Math.atan2(ay + t * dy, ax + t * dx))); }); });
  const mk = (a0, a1) => { if (a1 - a0 > 1e-6) addObj({ type: 'arc', c: o.c, u: o.u, v: o.v, a0, a1, layer: o.layer }); };
  if (o.type === 'circle') { as = [...new Set(as.map(r6))].sort((a, b) => a - b); if (as.length < 2) return false; as.forEach((a, i) => mk(a, i < as.length - 1 ? as[i + 1] : as[0] + TAU)); }
  else { const span = o.a1 - o.a0, rel = [...new Set(as.map(a => r6(norm(a - o.a0))))].filter(x => x > 1e-6 && x < span - 1e-6).sort((a, b) => a - b); if (!rel.length) return false; const b = [0].concat(rel, [span]); for (let i = 0; i < b.length - 1; i++) mk(o.a0 + b[i], o.a0 + b[i + 1]); }
  removeObj(o.id); return true;
}
def('Split', async () => { const ids = await getObjects('Select curves to split, then Done', isCurve); setSel([]); await ask({ kind: 'objects', prompt: 'Select the cutting objects, then Done' }); const cut = [...sel].filter(id => !ids.includes(id)), segs = [];
  cut.forEach(cid => tess(byId(cid)).L.forEach(l => { for (let i = 0; i < l.pts.length - 1; i++) segs.push([l.pts[i], l.pts[i + 1]]); if (l.closed) segs.push([l.pts[l.pts.length - 1], l.pts[0]]); })); let n = 0; ids.forEach(id => { if (splitOne(byId(id), segs)) n++; }); setSel([]); log(n ? `Split ${n} curve${n > 1 ? 's' : ''}.` : 'The cutting objects do not cross those curves.'); });
def('ArrayPolar', async () => { const ids = await getObjects('Select objects to array'), cp = cpx(); const c = await needPoint('Center of the array'); const n = Math.round(await getNumber('Total number of items', 6, { plain: true })); if (!(n > 1)) throw new Cancel(); const ang = await getNumber('Angle to fill', 360, { angle: true }); const step = Math.abs(ang) >= 360 ? ang / n : ang / (n - 1); for (let i = 1; i < n; i++) cloneIds(ids, rotM(c, cp.n, step * i)); });
def('ScaleNU', async () => { const ids = await getObjects('Select objects to scale'); const c = await needPoint('Origin point'); const f = []; for (const ax of ['X', 'Y', 'Z']) { const k = await getNumber(ax + ' scale factor', 1, { plain: true }); if (!k) throw new Cancel(); f.push(k); }
  xformIds(ids, new THREE.Matrix4().makeTranslation(c.x, c.y, c.z).multiply(new THREE.Matrix4().makeScale(f[0], f[1], f[2])).multiply(new THREE.Matrix4().makeTranslation(-c.x, -c.y, -c.z))); }, ['scale1d', 'scale2d']);
def('DimAligned', async () => { const cp = cpx(), a = await needPoint('First dimension point'), b = await needPoint('Second dimension point', { base: a, preview: p => [[a, p]] }); if (a.distanceTo(b) < 1e-9) throw new Cancel(); const mk = off => ({ type: 'dim', a: A(a), b: A(b), off: A(off), d: A(b.clone().sub(a).normalize()), n: A(cp.n) });
  const off = await needPoint('Dimension line location', { preview: p => dimGeom(mk(p)).lines }); const o = mk(off); ensureLayer('Dimensions', '#8a2be2'); o.layer = 'Dimensions'; addObj(o); log('Dimension: ' + dimGeom(o).text); }, ['da']);
def('Angle', async () => { const c = await needPoint('Corner point of the angle'), a = await needPoint('First direction', { base: c, preview: p => [[c, p]] }), b = await needPoint('Second direction', { base: c, preview: p => [[c, a], [c, p]] }); const d = a.clone().sub(c).angleTo(b.clone().sub(c)) * 180 / Math.PI; log(`Angle = ${Math.round(d * 1000) / 1000}°`); });
def('ZoomSelected', async () => { if (!sel.size) return log('Nothing selected.'); zoomExtents([...sel]); }, ['zs']);
def('Isolate', async () => { const ids = await getObjects('Select the objects to keep visible'); const keep = new Set(ids); doc.objects.forEach(o => { if (!keep.has(o.id)) o.hidden = true; }); dirty = true; repaintAll(); log('Everything else is hidden. Show brings it back.'); });
// solids that need the kernel
const perp = n => { const a = Math.abs(n.x) < 0.9 ? V(1, 0, 0) : V(0, 1, 0); return a.addScaledVector(n, -a.dot(n)).normalize(); };
function cutSolid(o, cutters) { const live = []; try { const s = toMan(o); live.push(s); const cs = cutters.map(c => { const m = toMan(c); live.push(m); return m; }), u = K.Manifold.union(cs); live.push(u); const r = K.Manifold.difference([s, u]); live.push(r); if (r.numTri() === 0) throw new Error('that would remove the whole solid'); becomeMesh(o, fromMan(r)); } finally { live.forEach(m => { try { m.delete(); } catch (e) {} }); } }
function overlap(o, c) { const live = []; try { const s = toMan(o), m = toMan(c); live.push(s, m); const i = K.Manifold.intersection([s, m]); live.push(i); return i.numTri() ? i.volume() : 0; } finally { live.forEach(m => { try { m.delete(); } catch (e) {} }); } }
function faceNormalAt(id, p) { const v = vis.get(id); if (!v || !v.mesh) return null; const s = toScreen(p, av); ray(av, s.x, s.y); const h = rc.intersectObject(v.mesh, false).find(x => x.point.distanceTo(p) < 0.05); if (!h || !h.face) return null; const n = h.face.normal.clone(); if (n.dot(rc.ray.direction) > 0) n.negate(); return n; }
const needKernel = () => ensureKernel().catch(() => { throw new Error('the solid kernel could not load'); });
def('Sphere', async () => { await needKernel(); const c = await needPoint('Center of sphere'); const r = await getPoint('Radius', { base: c, num: true, preview: p => [circlePrev(c, p.distanceTo(c), cpx())] }), R = r.num != null ? r.num : r.pt.distanceTo(c); if (!(R > 0)) throw new Cancel(); const m = K.Manifold.sphere(R, 48), t = m.translate([c.x, c.y, c.z]); const f = fromMan(t); m.delete(); t.delete(); setSel([addObj({ type: 'mesh', data: putMesh(f), name: 'Sphere' }).id]); });
def('Hole', async () => { await needKernel(); const ids = await getObjects('Select the solid to drill, then Done', isSolid), id = ids[0]; const dia = await getNumber('Hole diameter', st.holeD || 0.25), dep = await getNumber('Hole depth (0 goes all the way through)', st.holeDep || 0); if (!(dia > 0)) throw new Cancel(); st.holeD = dia; st.holeDep = dep; setSel([]);
  for (;;) { const r = await getPoint('Tap the centre of each hole on the solid, then Done', { enter: true }); if (!r.pt) return; const p = r.pt, n = faceNormalAt(id, p) || cpx().n.clone(), u = perp(n).multiplyScalar(dia / 2), o = p.clone().addScaledVector(n, 0.02);
    try { cutSolid(byId(id), [{ type: 'extrusion', smooth: true, pts: arcPts({ type: 'circle', c: A(o), u: A(u), v: A(n.clone().cross(u)) }).map(A), dir: A(n.clone().multiplyScalar(-((dep || 2000) + 0.02))) }]); } catch (e) { log('Could not drill there: ' + e.message, true); } draw(); } }, ['drill']);
def('MakeHole', async () => { await needKernel(); const cids = await getObjects('Select closed curves drawn on the solid, then Done', o => o.type === 'circle' || (o.type === 'polyline' && o.closed && o.pts.length > 2)); setSel([]); await ask({ kind: 'objects', prompt: 'Select the solid to cut, then Done' }); const sid = [...sel].find(i => isSolid(byId(i))); if (!sid) { log('No solid was selected.'); throw new Cancel(); }
  const dep = await getNumber('Depth of cut (0 goes all the way through)', st.pockD == null ? 0.375 : st.pockD); st.pockD = dep; const o = byId(sid);
  const cutters = cids.map(cid => { const c = byId(cid), pts = c.type === 'circle' ? arcPts(c) : c.pts.map(T), n = newell(pts), smooth = c.type === 'circle', mk = (from, len) => ({ type: 'extrusion', smooth, pts: pts.map(q => A(q.clone().addScaledVector(n, from))), dir: A(n.clone().multiplyScalar(len)) });
    if (!dep) return mk(-2000, 4000); const a = mk(-0.01, dep + 0.01), b = mk(0.01, -(dep + 0.01)); return overlap(o, a) >= overlap(o, b) ? a : b; });
  cutSolid(o, cutters); setSel([sid]); log('Cut made. The curves are still there; delete them if you do not need them.'); }, ['pocket', 'cutout']);
// editable sizes for plain boxes
function boxInfo(o) { if (o.type !== 'extrusion' || o.smooth || o.pts.length !== 4 || (o.group && doc.groups[o.group] && doc.groups[o.group].kind === 'cabinet')) return null; const p = o.pts.map(T), e1 = p[1].clone().sub(p[0]), e2 = p[3].clone().sub(p[0]), d = T(o.dir);
  if (Math.abs(e1.dot(e2)) > 1e-6 || Math.abs(e1.dot(d)) > 1e-6 || Math.abs(e2.dot(d)) > 1e-6 || p[2].distanceTo(p[1].clone().add(e2)) > 1e-6) return null; const nm = e => { const a = [Math.abs(e.x), Math.abs(e.y), Math.abs(e.z)], i = a.indexOf(Math.max(...a)); return a[i] / e.length() > 0.9999 ? 'XYZ'[i] + ' size' : 'Side'; }; return { p0: p[0], e: [e1, e2, d], names: [nm(e1), nm(e2), nm(d)] }; }
function resizeBox(o, i, len) { const b = boxInfo(o); if (!b || !(len > 0)) return; b.e[i].setLength(len); const [e1, e2, d] = b.e, p0 = b.p0; o.pts = [p0, p0.clone().add(e1), p0.clone().add(e1).add(e2), p0.clone().add(e2)].map(A); o.dir = A(d); touch(o); commit(); }

/* ---------- Rhino-style command behaviour ---------- */
var shiftDown = false, macroQ = [], cmdHist = [], cmdHi = -1, newIds = [], lastIds = [], sedRunning = false;
addEventListener('keydown', e => { if (e.key === 'Shift') shiftDown = true; }); addEventListener('keyup', e => { if (e.key === 'Shift') shiftDown = false; }); addEventListener('blur', () => { shiftDown = false; });
function resolveCmd(name) { const n = String(name).replace(/^[!\-_'\s]+/, '').toLowerCase(); if (!n) return null; if (CMD[n]) return n; if (ALIAS[n]) return ALIAS[n]; const ow = st.opt && st.opt.aliases[n.toUpperCase()]; if (ow && !/\s/.test(ow.trim())) { const q = ow.replace(/^[!\-_'\s]+/, '').toLowerCase(); if (CMD[q]) return q; } const m = Object.keys(CMD).filter(k => k.startsWith(n) && !CMD[k].quiet); return m.length === 1 ? m[0] : null; }
// first corner (or centre), then the other corner, or a typed length followed by a typed width
async function baseRect(cp, F, kL, kW, what) {
  let center = false, a; const half = () => center ? 0.5 : 1;
  const lw = (L, W, q) => { const d = q ? q.clone().sub(a) : null, sx = d && d.dot(cp.x) < -1e-9 ? -1 : 1, sy = d && d.dot(cp.y) < -1e-9 ? -1 : 1; return a.clone().addScaledVector(cp.x, sx * L * half()).addScaledVector(cp.y, sy * W * half()); };
  const pts = p => rectPts(center ? a.clone().multiplyScalar(2).sub(p) : a, p, cp), typed = () => { const v = F.get(); return v[kL] > 0 && v[kW] > 0 ? v : null; };
  for (;;) { const r = await getPoint(center ? `Center of ${what}` : `First corner of ${what}`, { options: [center ? 'Corner' : 'Center'] }); if (r.opt) { center = !center; continue; } if (!r.pt) throw new Cancel(); a = r.pt; break; }
  if (typed()) { const v = typed(); return pts(lw(v[kL], v[kW], null)); }
  const r = await getPoint(`Other corner of ${what} or length`, { base: a, rect: half(), num: true, enter: true, okLabel: 'Use typed sizes', preview: p => [{ pts: pts(p), closed: true }] });
  if (r.pt) return pts(r.pt);
  if (r.num == null) { const v = typed(); if (!v) { log('Type a length, pick a corner, or fill in the size boxes.'); throw new Cancel(); } return pts(lw(v[kL], v[kW], r.lastP)); }
  const L = Math.abs(r.num), wOf = p => Math.abs(p.clone().sub(a).dot(cp.y)) / half();
  const r2 = await getPoint('Width. Press Enter to use length', { base: a, nodyn: true, num: true, enter: true, okLabel: 'Use length', preview: p => [{ pts: pts(lw(L, wOf(p), p)), closed: true }] });
  const W = r2.num != null ? Math.abs(r2.num) : r2.pt ? wOf(r2.pt) : L; return Object.assign(pts(lw(L, W, r2.pt || r2.lastP || r.lastP)), { W });
}
def('Rectangle', async () => { const cp = cpx(), F = showSizes([['W', 'Length'], ['H', 'Width']]); const base = await baseRect(cp, F, 'W', 'H', 'rectangle'); addObj({ type: 'polyline', pts: base.map(A), closed: true }); }, ['rec', 'rect']);
def('Box', async () => { const cp = cpx(), F = showSizes([['W', 'Length'], ['D', 'Width'], ['H', 'Height']]); const base = await baseRect(cp, F, 'W', 'D', 'base');
  let h = F.get().H; if (!h) h = await getHeight('Height. Press Enter to use width', base[0], cp.n, base.W || st.lastH, x => boxLines(base, cp.n.clone().multiplyScalar(x)), F, 'H'); if (!h) throw new Cancel(); st.lastH = Math.abs(h);
  setSel([addObj({ type: 'extrusion', pts: base.map(A), dir: A(cp.n.clone().multiplyScalar(h)) }).id]); });
def('Circle', async () => { const cp = cpx(), F = showSizes([['R', 'Radius'], ['Dia', 'Diameter']]), rad = () => { const v = F.get(); return v.R > 0 ? v.R : v.Dia > 0 ? v.Dia / 2 : 0; };
  const r0 = await getPoint('Center of circle', { options: ['2Point', '3Point'], preview: p => rad() ? [circlePrev(p, rad(), cp)] : [] });
  if (r0.opt === '2Point') { const a = await needPoint('Start of diameter'), b = await needPoint('End of diameter', { base: a, preview: p => [circlePrev(a.clone().add(p).multiplyScalar(0.5), a.distanceTo(p) / 2, cp), [a, p]] }); if (a.distanceTo(b) < 1e-9) throw new Cancel(); addObj(circleObj(a.clone().add(b).multiplyScalar(0.5), a.distanceTo(b) / 2, cp)); return; }
  if (r0.opt === '3Point') { const a = await needPoint('First point on circle'), b = await needPoint('Second point on circle', { base: a, preview: p => [[a, p]] }), mk = p => { const k = circle3(a, b, p); if (!k) return null; const u = a.clone().sub(k.c); return { type: 'circle', c: A(k.c), u: A(u), v: A(k.n.clone().cross(u)) }; }, c3 = await needPoint('Third point on circle', { preview: p => { const o = mk(p); return o ? [{ pts: arcPts(o), closed: true }] : []; } }), o = mk(c3); if (!o) throw new Cancel(); addObj(o); return; }
  if (!r0.pt) throw new Cancel(); const c = r0.pt; let R = rad(), dia = false;
  while (!R) { const r = await getPoint(dia ? 'Diameter' : 'Radius', { base: c, num: true, enter: true, okLabel: 'Use typed sizes', options: [dia ? 'Radius' : 'Diameter'], preview: p => [circlePrev(c, p.distanceTo(c), cp), [c, p]] });
    if (r.opt) { dia = !dia; continue; } R = r.num != null ? (dia ? r.num / 2 : r.num) : r.pt ? r.pt.distanceTo(c) : rad(); if (!(R > 1e-6)) throw new Cancel(); }
  addObj(circleObj(c, Math.abs(R), cp)); }, ['c']);
async function withCopy(prompt, copy0) { let copy = copy0; for (;;) { const r = await getPoint(prompt, { options: [`Copy=${copy ? 'Yes' : 'No'}`] }); if (r.opt) { copy = !copy; continue; } if (!r.pt) throw new Cancel(); return { pt: r.pt, copy }; } }
def('Rotate', async () => { const ids = await getObjects('Select objects to rotate'), cp = cpx(), L = selLines(ids), { pt: c, copy } = await withCopy('Center of rotation', false); let ang;
  const r = await getPoint('Angle or first reference point <90>', { base: c, num: true, enter: true, okLabel: '90°', preview: p => [[c, p]] });
  if (r.num != null) ang = r.num; else if (r.pt) { const p1 = r.pt, e1 = p1.clone().sub(c), angOf = p => { const e2 = p.clone().sub(c); return Math.atan2(e1.clone().cross(e2).dot(cp.n), e1.dot(e2)) * 180 / Math.PI; };
    const r2 = await getPoint('Second reference point', { base: c, num: true, preview: p => [[c, p1], [c, p], ...moved(L, rotM(c, cp.n, angOf(p)))] }); ang = r2.num != null ? r2.num : angOf(r2.pt); } else ang = 90;
  const M = rotM(c, cp.n, ang); if (copy) setSel(cloneIds(ids, M)); else xformIds(ids, M); log(`Rotated ${Math.round(ang * 1000) / 1000}°.`); }, ['ro']);
def('Scale', async () => { const ids = await getObjects('Select objects to scale'), L = selLines(ids), { pt: c, copy } = await withCopy('Origin point', false); let f; const sm = k => new THREE.Matrix4().makeTranslation(c.x, c.y, c.z).multiply(new THREE.Matrix4().makeScale(k, k, k)).multiply(new THREE.Matrix4().makeTranslation(-c.x, -c.y, -c.z));
  const r = await getPoint('Scale factor or first reference point', { base: c, num: true, preview: p => [[c, p]] });
  if (r.num != null) f = r.num; else { const d1 = r.pt.distanceTo(c); if (d1 < 1e-9) throw new Cancel(); const r2 = await getPoint('Second reference point', { base: c, num: true, preview: p => [[c, p], ...moved(L, sm(p.distanceTo(c) / d1))] }); f = r2.num != null ? r2.num / d1 : r2.pt.distanceTo(c) / d1; }
  if (!(f > 0)) throw new Cancel(); if (copy) setSel(cloneIds(ids, sm(f))); else xformIds(ids, sm(f)); log(`Scaled by ${Math.round(f * 10000) / 10000}.`); });
def('Mirror', async () => { const ids = await getObjects('Select objects to mirror'), cp = cpx(), L = selLines(ids), { pt: a, copy } = await withCopy('Start of mirror plane', true);
  const b = await needPoint('End of mirror plane', { base: a, preview: p => p.distanceTo(a) > 1e-6 ? [[a, p], ...moved(L, mirrorM(a, p, cp.n))] : [] }); if (b.distanceTo(a) < 1e-6) throw new Cancel(); const M = mirrorM(a, b, cp.n); if (copy) cloneIds(ids, M); else xformIds(ids, M); }, ['mi']);
def('ZoomExtents', async () => zoomExtents(), ['ze', 'zea', 'zoomextents']);
def('Zoom', async () => { const v = av, r = await getPoint('Pick the first corner of a window to zoom, or choose an option', { options: ['Extents', 'Selected', 'In', 'Out'], enter: true, okLabel: 'Extents' });
  if (r.opt === 'Extents' || r.enter) return zoomExtents(); if (r.opt === 'Selected') return sel.size ? zoomExtents([...sel]) : log('Nothing selected.'); if (r.opt === 'In') return zoom(v, 0.6); if (r.opt === 'Out') return zoom(v, 1.6);
  const a = r.pt, b = await needPoint('Other corner of zoom window', { preview: p => [{ pts: rectPts(a, p, v.cp), closed: true }] }); zoomExtents(null, new THREE.Box3().setFromPoints([a, b])); }, ['z']);
// free-form curves
function splinePts(o) { const P = o.pts; if (P.length < 3) return P.map(T);
  if (o.interp) { const p = P.map(T), out = []; for (let i = 0; i < p.length - 1; i++) { const p0 = p[Math.max(0, i - 1)], p1 = p[i], p2 = p[i + 1], p3 = p[Math.min(p.length - 1, i + 2)]; for (let k = 0; k < 12; k++) { const t = k / 12, t2 = t * t, t3 = t2 * t; out.push(V().addScaledVector(p0, -0.5 * t3 + t2 - 0.5 * t).addScaledVector(p1, 1.5 * t3 - 2.5 * t2 + 1).addScaledVector(p2, -1.5 * t3 + 2 * t2 + 0.5 * t).addScaledVector(p3, 0.5 * t3 - 0.5 * t2)); } } out.push(p[p.length - 1]); return out; }
  const n = P.length, d = Math.min(o.deg || 3, n - 1), knots = []; for (let i = 0; i < n + d + 1; i++) knots.push(i <= d ? 0 : i >= n ? 1 : (i - d) / (n - d)); return bspline(P, knots, d, null, Math.max(24, n * 10)).map(T); }
async function splineCmd(interp) { const pts = [], mk = extra => splinePts({ pts: pts.concat(extra ? [extra] : []).map(A), deg: 3, interp });
  for (;;) { const r = await getPoint(pts.length ? 'Next point' : 'Start of curve', { base: pts[pts.length - 1], enter: pts.length >= 2, options: pts.length ? ['Undo'] : [], preview: p => [mk(p)].concat(interp ? [] : [pts.concat([p])]) });
    if (r.pt) pts.push(r.pt); else if (r.opt === 'Undo') pts.pop(); else { if (pts.length >= 2) addObj({ type: 'spline', pts: pts.map(A), deg: 3, interp }); return; } } }
def('Curve', () => splineCmd(false), ['crv']); def('InterpCrv', () => splineCmd(true), ['interpcurve']);
def('SelLast', async () => setSel(lastIds.filter(byId)));
def('SelCrv', async () => setSel(doc.objects.filter(o => shown(o) && isCurve(o)).map(o => o.id)));
def('SelPt', async () => setSel(doc.objects.filter(o => shown(o) && o.type === 'point').map(o => o.id)));
def('SelSolid', async () => setSel(doc.objects.filter(o => shown(o) && isSolid(o)).map(o => o.id)), ['selpolysrf', 'selsrf', 'selmesh', 'selextrusion']);
def('Invert', async () => { const cur = new Set(sel); setSel(doc.objects.filter(o => shown(o) && !cur.has(o.id)).map(o => o.id)); });
def('ChangeLayer', async () => { const ids = await getObjects('Select objects to change layer'); const r = await ask({ kind: 'option', prompt: 'Move to which layer?', options: doc.layers.map(l => l.name) }); if (!r.opt) throw new Cancel(); ids.forEach(id => { byId(id).layer = r.opt; paint(id); }); dirty = true; });
def('Grid', async () => { st.grid = st.grid === false; st.opt.showGrid = st.grid; draw(); log(`Grid ${st.grid === false ? 'off' : 'on'}.`); });
// dragging objects to move them (mouse)
function startDragMove(d, v, e) { if (!sel.has(d.mvId)) setSel([d.mvId], e.shiftKey ? 'add' : null); d.mode = 'move'; d.ids = [...sel]; d.L = selLines(d.ids); ray(v, d.x0, d.y0); const ms = []; d.ids.forEach(id => { const z = vis.get(id); if (z && z.mesh && z.g.visible) ms.push(z.mesh); }); const h = rc.intersectObjects(ms, false); d.o = h.length ? h[0].point.clone() : planeHit(v, d.x0, d.y0); d.delta = V(); }
function dragMove(d, v, p, e) { if (!d.o) return; const q = planeHit(v, p.x, p.y, d.o); if (!q) return; let dl = q.sub(d.o); const cp = v.cp;
  if (st.gridSnap) dl = cp.x.clone().multiplyScalar(Math.round(dl.dot(cp.x) / st.snapStep) * st.snapStep).addScaledVector(cp.y, Math.round(dl.dot(cp.y) / st.snapStep) * st.snapStep).addScaledVector(cp.n, dl.dot(cp.n));
  if (st.ortho !== e.shiftKey) { let ax = cp.x, m = -1; [cp.x, cp.y, cp.n].forEach(a => { const k = Math.abs(dl.dot(a)); if (k > m) { m = k; ax = a; } }); dl = ax.clone().multiplyScalar(dl.dot(ax)); }
  d.delta = dl; setPreview(moved(d.L, new THREE.Matrix4().makeTranslation(dl.x, dl.y, dl.z))); $('#coords').textContent = `moved  x ${fmt(dl.x)}  y ${fmt(dl.y)}  z ${fmt(dl.z)}`; }
function endDragMove(d) { setPreview([]); if (d.delta && d.delta.length() > 1e-9) { xformIds(d.ids, new THREE.Matrix4().makeTranslation(d.delta.x, d.delta.y, d.delta.z)); commit(); } }

/* ---------- script editor ---------- */
const sed = $('#sed'), sedTabs = [], problems = []; let sedCur = -1, cm = null, pendingScript = null, untitled = 0, runName = '', errMarks = [];
const TEMPLATES = {
  'Python 3 script': `#! python3
import rhinoscriptsyntax as rs
import scriptcontext as sc

`,
  'Script with prompts': `#! python3
import rhinoscriptsyntax as rs

def main():
    pt = rs.GetPoint("Pick a point")
    if pt is None:
        return
    radius = rs.GetReal("Radius", 2.0)
    if radius is None:
        return
    rs.AddCircle(pt, radius)

if __name__ == "__main__":
    main()
`,
  'Cabinet run': `#! python3
import rhinoscriptsyntax as rs
import amario

start = rs.GetPoint("Back-left corner of the run")
if start:
    x = start.X
    for width in (18, 30, 36):
        amario.cabinet('base', at=(x, start.Y, start.Z), width=width)
        x += width
`
};
function scripts() { try { return JSON.parse(localStorage.getItem('amario-cad-scripts') || '{}'); } catch (e) { return {}; } }
function saveScripts(m) { try { localStorage.setItem('amario-cad-scripts', JSON.stringify(m)); return true; } catch (e) { return false; } }
const pyStat = s => { $('#pystat').textContent = s; $('#sedstat').textContent = s; };
function sedOut(s, err) { const d = document.createElement('div'); if (err) d.className = 'err'; d.textContent = s; const l = $('#sedlog'); l.appendChild(d); while (l.childNodes.length > 800) l.firstChild.remove(); l.scrollTop = l.scrollHeight; }
// The editor opens in its own browser window. Where windows are not allowed it floats inside the page instead.
let sedInside = false; try { sedInside = localStorage.getItem('amario-cad-sedinside') === '1'; } catch (e) {}
function sedPopOut() {
  if (isPhone() || sedInside) return false; let w = null;
  try { w = window.open('', 'amario-script-editor', `popup=yes,width=1040,height=820,left=${Math.max(0, screenX + 80)},top=${Math.max(0, screenY + 60)}`); if (w) void w.document.body; } catch (e) { w = null; }
  if (!w) return false;
  const d = w.document; d.open(); d.write('<!DOCTYPE html><html lang="en"><head><meta charset="utf-8"><title>Script Editor - Amario Millwork CAD</title></head><body></body></html>'); d.close();
  [...document.styleSheets].forEach(sh => { try { const c = d.createElement('style'); c.textContent = [...sh.cssRules].map(r => r.cssText).join('\n'); d.head.appendChild(c); } catch (e) { if (sh.href) { const c = d.createElement('link'); c.rel = 'stylesheet'; c.href = sh.href; c.onload = () => cm && cm.refresh(); d.head.appendChild(c); } } }); [60, 250, 800].forEach(t => setTimeout(() => edWin === w && cm && cm.refresh(), t));
  d.documentElement.className = document.documentElement.className; d.documentElement.style.cssText = document.documentElement.style.cssText; for (const k in document.documentElement.dataset) d.documentElement.dataset[k] = document.documentElement.dataset[k];
  edWin = w; d.body.appendChild(d.adoptNode(sed)); d.body.style.cssText = 'display:block;margin:0'; sed.classList.add('inwin'); sed.style.cssText = '';
  const back = () => { if (edWin !== w) return; edWin = null; sed.classList.remove('inwin'); sed.hidden = true; document.body.appendChild(document.adoptNode(sed)); };
  w.addEventListener('pagehide', back); w.addEventListener('resize', () => cm && cm.refresh());
  d.addEventListener('keydown', e => { if (e.defaultPrevented) return; if (e.key === 'F5') { e.preventDefault(); sedRun(); } else if ((e.ctrlKey || e.metaKey) && e.key.toLowerCase() === 's') { e.preventDefault(); sedSave(false); } });
  const t = setInterval(() => { if (edWin !== w) clearInterval(t); else if (w.closed) { clearInterval(t); back(); } }, 700); return true;
}
addEventListener('pagehide', () => { if (edOn()) edWin.close(); });
function sedClose() { sed.hidden = true; if (edOn()) edWin.close(); }
function sedFloat() { if (isPhone() || sed.style.width) return; sed.style.cssText = `left:${Math.max(10, innerWidth - 940)}px;top:70px;width:${Math.min(920, innerWidth - 30)}px;height:${Math.max(360, innerHeight - 130)}px`; }
sed.appendChild($('#pyfile'));
{ const bar = $('#sedmenu'); bar.addEventListener('pointerdown', e => { if (edOn() || isPhone() || e.target.closest('button,details')) return; const r = sed.getBoundingClientRect(), ox = e.clientX - r.left, oy = e.clientY - r.top; bar.setPointerCapture(e.pointerId); const mv = q => { sed.style.left = Math.max(60 - r.width, Math.min(innerWidth - 60, q.clientX - ox)) + 'px'; sed.style.top = Math.max(0, Math.min(innerHeight - 40, q.clientY - oy)) + 'px'; }, up = () => { bar.removeEventListener('pointermove', mv); bar.removeEventListener('pointerup', up); bar.removeEventListener('pointercancel', up); }; bar.addEventListener('pointermove', mv); bar.addEventListener('pointerup', up); bar.addEventListener('pointercancel', up); });
  new ResizeObserver(() => { if (cm && !sed.hidden) cm.refresh(); }).observe(sed); }
const sedAsk = async (t, d) => { if (edOn()) { const r = edWin.prompt(t, d || ''); return r == null ? null : r.trim(); } return askName(t, d); };
function sedAway(on) { if (edOn()) { if (on) { pyStat('Waiting for you in the drawing window.'); try { window.focus(); } catch (e) {} } return; } if (sed.hidden) return; if (on && !isPhone()) return; sed.classList.toggle('away', on); $('#sedback').hidden = !on; if (!on && cm) setTimeout(() => cm.refresh(), 0); }
function sedTray(name) { sed.dataset.tray = name; $$('#sedtrays [data-tray]').forEach(b => b.classList.toggle('on', b.dataset.tray === name)); }
function sedDrawProblems() { const el = $('#sedprob'); el.textContent = ''; $('#sedtrays [data-tray=problems]').textContent = 'Problems' + (problems.length ? ` (${problems.length})` : '');
  if (!problems.length) { el.textContent = 'No problems found the last time a script ran.'; return; }
  problems.forEach(p => { const b = document.createElement('button'); b.type = 'button'; b.textContent = `${p.tab}${p.line ? ', line ' + p.line : ''}: ${p.msg}`; b.onclick = () => { const i = sedTabs.findIndex(t => t.name === p.tab); if (i >= 0) { sedShow(i); if (p.line) { cm.setCursor(p.line - 1, 0); cm.scrollIntoView({ line: p.line - 1, ch: 0 }, 60); cm.focus(); } } }; el.appendChild(b); }); }
function sedMarks() { errMarks.forEach(h => { try { cm.removeLineClass(h, 'background', 'errline'); } catch (e) {} }); errMarks = []; const t = sedTabs[sedCur]; if (!t || !cm) return; problems.forEach(p => { if (p.tab === t.name && p.line > 0 && p.line <= cm.lineCount()) errMarks.push(cm.addLineClass(p.line - 1, 'background', 'errline')); }); }
function sedProblem(line, msg) { problems.push({ tab: runName, line, msg }); sedDrawProblems(); sedMarks(); sedTray('problems'); }
function sedDrawTabs() { const el = $('#sedtabs'); el.textContent = ''; sedTabs.forEach((t, i) => { const b = document.createElement('div'); b.className = 'tb' + (i === sedCur ? ' on' : ''); const n = document.createElement('button'); n.type = 'button'; n.textContent = t.name + (t.dirty ? ' •' : ''); n.onclick = () => sedShow(i); const x = document.createElement('button'); x.type = 'button'; x.className = 'x'; x.textContent = '×'; x.setAttribute('aria-label', 'Close ' + t.name); x.onclick = () => sedCloseTab(i); b.appendChild(n); b.appendChild(x); el.appendChild(b); });
  const p = document.createElement('button'); p.type = 'button'; p.className = 'plus'; p.textContent = '+'; p.title = 'New script'; p.setAttribute('aria-label', 'New script'); p.onclick = () => sedNew(); el.appendChild(p); $('#sedfile').textContent = sedTabs[sedCur] ? sedTabs[sedCur].name : ''; }
function sedCloseTab(i) { sedTabs.splice(i, 1); if (!sedTabs.length) sedNew(); else sedShow(Math.min(i, sedTabs.length - 1)); }
function sedDrawList() { const el = $('#sedlist'); el.textContent = ''; const mine = scripts(), sec = (title, names, open, del) => { const h = document.createElement('h4'); h.textContent = title; el.appendChild(h); if (!names.length) { const p = document.createElement('p'); p.textContent = 'Nothing saved yet.'; el.appendChild(p); }
    names.forEach(k => { const r = document.createElement('div'); r.className = 'it'; const b = document.createElement('button'); b.type = 'button'; b.textContent = k; b.onclick = () => open(k); r.appendChild(b); if (del) { const x = document.createElement('button'); x.type = 'button'; x.className = 'x'; x.textContent = '×'; x.setAttribute('aria-label', 'Delete ' + k); x.onclick = () => { const m = scripts(); delete m[k]; saveScripts(m); sedDrawList(); refreshPyTab(); pyStat(`Deleted "${k}".`); }; r.appendChild(x); } el.appendChild(r); }); };
  sec('Scripts', Object.keys(mine), k => sedOpenScript(k, mine[k], false), true); sec('Templates', Object.keys(TEMPLATES), k => sedNew(k), false); sec('Examples', Object.keys(EXAMPLES), k => sedOpenScript(k, EXAMPLES[k], true), false); }
function sedShow(i) { sedCur = i; cm.swapDoc(sedTabs[i].doc); sedDrawTabs(); sedMarks(); sedPos(); }
function sedPos() { if (!cm) return; const c = cm.getCursor(); $('#sedpos').textContent = `Ln ${c.line + 1}, Col ${c.ch + 1}`; }
function sedOpenScript(name, code, example) { sedOpen(true); let i = sedTabs.findIndex(t => t.name === name); if (i < 0) { sedTabs.push({ name, doc: CodeMirror.Doc(code || '', 'python'), example: !!example, dirty: false }); i = sedTabs.length - 1; } sedShow(i); }
function sedNew(tpl) { sedOpen(true); untitled++; sedTabs.push({ name: 'Untitled-' + untitled + '.py', doc: CodeMirror.Doc(TEMPLATES[tpl] || TEMPLATES['Python 3 script'], 'python'), fresh: true, dirty: false }); sedShow(sedTabs.length - 1); const d = sedTabs[sedCur].doc; cm.setCursor(d.lineCount() - 1, 0); }
async function sedSave(as) { const t = sedTabs[sedCur]; if (!t) return; let name = t.name; if (as || t.example || t.fresh) { name = await sedAsk('Save script as', t.example || t.fresh ? '' : t.name); if (!name) return; if (!/\.py$/i.test(name)) name += '.py'; if (EXAMPLES[name]) return pyStat('Pick a name that is not an example.'); }
  const m = scripts(); m[name] = cm.getValue(); if (!saveScripts(m)) return pyStat('This browser would not store the script.'); t.name = name; t.example = t.fresh = t.dirty = false; sedDrawTabs(); sedDrawList(); refreshPyTab(); pyStat(`Saved "${name}" in this browser.`); }
function sedComment(c) { const a = c.getCursor('from').line, b = c.getCursor('to').line, lines = []; for (let i = a; i <= b; i++) lines.push(c.getLine(i)); const all = lines.every(l => !l.trim() || /^\s*#/.test(l));
  c.operation(() => { for (let i = a; i <= b; i++) { const l = c.getLine(i); if (!l.trim()) continue; const nl = all ? l.replace(/^(\s*)# ?/, '$1') : l.replace(/^(\s*)/, '$1# '); c.replaceRange(nl, { line: i, ch: 0 }, { line: i, ch: l.length }); } }); }
function sedOpen(quiet) {
  const fresh = sed.hidden; sed.hidden = false; if (edOn()) edWin.focus(); else if (fresh && !sedPopOut()) sedFloat(); sed.classList.remove('away'); $('#sedback').hidden = true;
  if (!cm) { if (isPhone()) sed.classList.add('nobrowser');
    cm = CodeMirror($('#sedcode'), { mode: 'python', lineNumbers: true, indentUnit: 4, tabSize: 4, indentWithTabs: false, extraKeys: { Tab: c => c.somethingSelected() ? c.indentSelection('add') : c.replaceSelection('    ', 'end'), 'Shift-Tab': c => c.indentSelection('subtract'), F5: () => sedRun(), 'Ctrl-Enter': () => sedRun(), 'Cmd-Enter': () => sedRun(), 'Ctrl-S': () => sedSave(false), 'Cmd-S': () => sedSave(false), 'Ctrl-/': sedComment, 'Cmd-/': sedComment } });
    cm.on('change', () => { const t = sedTabs[sedCur]; if (t && !t.dirty) { t.dirty = true; sedDrawTabs(); } }); cm.on('cursorActivity', sedPos); sedTray('terminal'); sedDrawProblems(); }
  sedDrawList(); if (!quiet && !sedTabs.length) { const mine = scripts(), k = Object.keys(mine)[0]; if (k) sedOpenScript(k, mine[k], false); else sedNew('Script with prompts'); } setTimeout(() => cm.refresh(), 0);
}
function sedRun() { if (running === 'runpythonscript') return; run('RunPythonScript'); }
async function sedHelp() { sedTray('terminal'); let p; try { pyStat('Loading Python…'); p = await ensurePy(); } catch (e) { pyStat(''); return sedOut('Python could not load here.', true); } pyStat('');
  const names = p.runPython("import rhinoscriptsyntax as _r\n', '.join(sorted(n for n in dir(_r) if n[0].isupper() and callable(getattr(_r, n)) and n not in ('Point3d', 'Vector3d', 'Plane', 'Line', 'Transform')))");
  sedOut(`rhinoscriptsyntax functions available here (${names.split(', ').length}):`); sedOut(names); sedOut('Also available: scriptcontext (sticky, escape_test, doc.Objects basics), Rhino.Geometry (Point3d, Vector3d, Plane, Line, Transform, BoundingBox), Rhino.RhinoApp.WriteLine, and amario (cabinet, box, cylinder, parts, fmt).'); sedOut('Eto dialogs work for the common controls. Not available: System and clr (.NET), the rest of RhinoCommon, Grasshopper. A script that imports those stops with a message saying so.'); }
const SED_ACT = { new: () => sedNew(), open: () => $('#pyfile').click(), save: () => sedSave(false), saveas: () => sedSave(true), closetab: () => sedCloseTab(sedCur), exit: () => sedClose(), inside: () => { sedInside = !sedInside; try { localStorage.setItem('amario-cad-sedinside', sedInside ? '1' : '0'); } catch (e) {} if (sedInside) { sedClose(); setTimeout(() => sedOpen(true), 150); } else { sed.hidden = true; sedOpen(true); } }, run: () => sedRun(),
  undo: () => cm.undo(), redo: () => cm.redo(), comment: () => sedComment(cm), selectall: () => cm.execCommand('selectAll'), browser: () => { sed.classList.toggle('nobrowser'); cm.refresh(); }, terminal: () => sedTray('terminal'), problems: () => sedTray('problems'),
  wide: () => { sed.classList.toggle('wide'); setTimeout(() => cm.refresh(), 0); }, clear: () => { $('#sedlog').textContent = ''; }, functions: () => sedHelp() };
sed.addEventListener('click', e => { const b = e.target.closest('[data-act]'), inMenu = e.target.closest('details.menu'); if (b) { $$('#sed details.menu').forEach(d => d.removeAttribute('open')); const f = SED_ACT[b.dataset.act]; if (f) f(); } else if (!inMenu) $$('#sed details.menu').forEach(d => d.removeAttribute('open')); const tr = e.target.closest('[data-tray]'); if (tr) sedTray(tr.dataset.tray); });
$$('#sed details.menu').forEach(d => d.addEventListener('toggle', () => { if (d.open) $$('#sed details.menu').forEach(o => { if (o !== d) o.removeAttribute('open'); }); }));
$('#sedback').onclick = () => sedAway(false);
$('#pyfile').onchange = async e => { const f = e.target.files[0]; e.target.value = ''; if (!f) return; const code = await f.text(); sedOpen(true); sedTabs.push({ name: f.name, doc: CodeMirror.Doc(code, 'python'), fresh: true, dirty: false }); sedShow(sedTabs.length - 1); };
function refreshPyTab() { const el = $('#pylist'); el.textContent = ''; const mine = scripts(), row = (k, code, ex) => { const r = document.createElement('div'); r.className = 'lay pyrow'; const s = document.createElement('span'); s.textContent = k; const a = document.createElement('button'); a.className = 'btn'; a.textContent = 'Run'; a.onclick = () => { pendingScript = { name: k, code }; run('RunPythonScript'); }; const b = document.createElement('button'); b.className = 'btn'; b.textContent = 'Edit'; b.onclick = () => sedOpenScript(k, code, ex); r.appendChild(s); r.appendChild(a); r.appendChild(b); el.appendChild(r); };
  Object.keys(mine).forEach(k => row(k, mine[k], false)); Object.keys(EXAMPLES).forEach(k => row(k, EXAMPLES[k], true)); }
$('#pyopen').onclick = () => sedOpen();
def('ScriptEditor', async () => sedOpen(), ['editpythonscript', 'python', 'script', 'editscript']); CMD.scripteditor.quiet = true;
def('RunPythonScript', async () => { let code, name;
  if (pendingScript) { ({ code, name } = pendingScript); pendingScript = null; } else if (!sed.hidden && sedTabs[sedCur]) { code = cm.getValue(); name = sedTabs[sedCur].name; }
  else { const m = scripts(), names = Object.keys(m).concat(Object.keys(EXAMPLES)); const r = await ask({ kind: 'option', prompt: 'Script to run', options: names }); name = r.opt; code = m[name] || EXAMPLES[name]; }
  await runPy(code, name); }, ['runscript', 'runpython']);
let LIB = null; const isLibScript = t => /def build_cabinet\(/.test(t) && /def resolve_type\(/.test(t) && /def load_library\(/.test(t);
const LIBCOL = { Drawers: '#bea078', Carcass: '#cdaa7d', Back: '#a0825f', Shelves: '#dcbe8c', Doors: '#7896af', Fronts: '#7896af', Hardware: '#5a5a5a' };
let libSrc = '';
async function libLoad(src) { if (LIB && libSrc === src) return; const p = await ensurePy(); p.globals.set('AMARIO_SRC', src); try { LIB = JSON.parse(p.runPython('import amario_bridge as _B\n_B.load(AMARIO_SRC)')); libSrc = src; } finally { p.runPython('del AMARIO_SRC'); } }
function libPartTris(p) { const CS = K.CrossSection, live = [], keep = x => (live.push(x), x), E = 0.02, poly = l => keep(new CS([l], 'NonZero')), circ = (x, y, r) => keep(keep(CS.circle(r, 24)).translate([x, y]));
  const rect = r => { const x0 = Math.min(r[0], r[2]), x1 = Math.max(r[0], r[2]), y0 = Math.min(r[1], r[3]), y1 = Math.max(r[1], r[3]); return poly([[x0, y0], [x1, y0], [x1, y1], [x0, y1]]); }, withDogs = (s, dog) => { dog.forEach(d => { s = keep(s.add(circ(d[0], d[1], d[2] + 0.002))); }); return s; };
  try { let prof = poly(p.outer); p.dog.forEach(d => { prof = keep(prof.subtract(circ(d[0], d[1], d[2] + 0.002))); }); p.inner.forEach(l => { prof = keep(prof.subtract(poly(l))); }); p.throughs.forEach(t => { prof = keep(prof.subtract(withDogs(rect(t.rect), t.dog))); }); p.holes.filter(h => h.thru).forEach(h => { prof = keep(prof.subtract(circ(h.x, h.y, h.r))); });
    let solid = keep(prof.extrude(p.T)); const cut = [], z = (f, d) => f === 'A' ? p.T - d : -E;
    p.pockets.forEach(k => cut.push(keep(keep(withDogs(rect(k.rect), k.dog).extrude(k.depth + E)).translate([0, 0, z(k.face, k.depth)])))); p.holes.filter(h => !h.thru).forEach(h => cut.push(keep(keep(circ(h.x, h.y, h.r).extrude(h.depth + E)).translate([0, 0, z(h.face, h.depth)])))); p.grooves.forEach(g => cut.push(keep(keep(poly(g.outline).extrude(g.depth + E)).translate([0, 0, z(g.face, g.depth)]))));
    if (cut.length) solid = keep(solid.subtract(keep(K.Manifold.union(cut)))); return fromMan(keep(solid.transform([...p.x, 0, ...p.y, 0, ...p.z, 0, ...p.o, 1]))); } finally { live.forEach(m => { try { m.delete(); } catch (e) {} }); } }
const libDlg = document.createElement('dialog'); libDlg.id = 'libdlg'; libDlg.innerHTML = '<h2>Design Library</h2><input type="text" id="libq" placeholder="Search products" aria-label="Search products"><div id="liblist"></div><div id="libsize"></div><div class="dlgbtns"><button type="button" class="btn" id="libcancel">Cancel</button><button type="button" class="btn pri" id="libok">Insert</button></div>'; document.body.appendChild(libDlg);
function libPick() { return new Promise(res => { let cur = st.libLast && LIB.types.includes(st.libLast) ? st.libLast : null, base = {}; const q = $('#libq'), list = $('#liblist'), size = $('#libsize');
  const drawSize = () => { size.textContent = ''; if (!cur) return; try { base = JSON.parse(py.runPython(`_B.params(${JSON.stringify(cur)})`)); } catch (e) { base = {}; } Object.entries(base).forEach(([k, v]) => { const l = document.createElement('label'); l.textContent = ({ W: 'Width', H: 'Height', D: 'Depth' })[k] || k; const i = document.createElement('input'); i.type = 'text'; i.value = fmt(v).replace(/"$/, ''); i.dataset.k = k; l.appendChild(i); size.appendChild(l); }); };
  const drawList = () => { list.textContent = ''; const f = q.value.trim().toLowerCase(); LIB.types.filter(t => !f || t.toLowerCase().includes(f)).forEach(t => { const b = document.createElement('button'); b.type = 'button'; b.textContent = t; if (t === cur) b.className = 'cur'; b.onclick = () => { cur = t; drawList(); drawSize(); }; list.appendChild(b); }); };
  const done = v => { libDlg.close(); q.oninput = null; res(v); }; q.value = ''; q.oninput = drawList; drawList(); drawSize(); $('#libcancel').onclick = () => done(null); libDlg.oncancel = e => { e.preventDefault(); done(null); };
  $('#libok').onclick = () => { if (!cur) return; const over = {}; size.querySelectorAll('input').forEach(i => { const v = parseLen(i.value); if (!isNaN(v) && v > 0 && Math.abs(v - base[i.dataset.k]) > 1e-9) over[i.dataset.k] = v; }); st.libLast = cur; done({ name: cur, over, dims: Object.assign({}, base, over) }); }; libDlg.showModal(); }); }
// a script built like the AMARIO_ Design Library has a Rhino-only window, but its product builder is plain Python: run that and show a product list instead
async function libRun(src) { sedOut('This is a Design Library script. Its own window needs Rhino, so its products are listed here instead.'); await libLoad(src); sedOut(`Design library ${LIB.version}: ${LIB.types.length} products.`); sedAway(true);
  const pick = await libPick(); if (!pick) throw new Cancel(); await ensureKernel(); let c; try { c = JSON.parse(py.runPython(`_B.build(${JSON.stringify(pick.name)}, ${JSON.stringify(JSON.stringify(pick.over))})`)); } catch (e) { log('The library could not build that product: ' + String(e.message || e).trim().split('\n').pop(), true); throw new Cancel(); }
  if (!c.parts.length) { log(`${pick.name} has no panels to draw. Hardware and mechanical items from the library are not drawn yet.`); return; }
  const W = pick.dims.W || 0, D = pick.dims.D || 0, cp = cpx(), at = await needPoint('Insertion point (front left corner, on the floor)', { preview: p => W && D ? [{ pts: [p, p.clone().addScaledVector(cp.x, W), p.clone().addScaledVector(cp.x, W).addScaledVector(cp.y, D), p.clone().addScaledVector(cp.y, D)], closed: true }] : [] });
  const gid = 'g' + (doc.nextId++), ids = []; doc.groups[gid] = { kind: 'library', name: pick.name }; let fail = 0;
  c.parts.forEach(p => { let f; try { f = libPartTris(p); } catch (e) { fail++; return; } if (!f.length) { fail++; return; } for (let i = 0; i < f.length; i += 3) { f[i] += at.x; f[i + 1] += at.y; f[i + 2] += at.z; } const o = trisToObj(f, p.name); o.part = true; o.group = gid; const L = p.layer || 'Carcass'; ensureLayer(L, (LIBCOL[L] || '#cdaa7d')); o.layer = L; ids.push(addObj(o).id); });
  dirty = true; setSel(ids); log(`Inserted ${pick.name}: ${ids.length} parts with their joinery and drilling cut in.` + (fail ? ` ${fail} part${fail > 1 ? 's' : ''} could not be built.` : '') + (c.hardware ? ` ${c.hardware} hardware item${c.hardware > 1 ? 's are' : ' is'} not drawn yet.` : '')); }
// files a script wrote with open(rs.SaveFileName(...)) are offered for saving
const fileSeen = {};
async function scriptFiles() { if (!py || !py.FS) return; let names = []; try { names = py.FS.readdir('/files').filter(n => n[0] !== '.'); } catch (e) { return; }
  for (const n of names) { try { const q = '/files/' + n, S = py.FS.stat(q); if (py.FS.isDir(S.mode)) continue; const data = py.FS.readFile(q), key = +S.mtime + ':' + data.length; if (!data.length || fileSeen[n] === key) continue; fileSeen[n] = key; const out = !webSave && !/\.(txt|csv|json|html|svg|pdf|png|jpg|zip)$/i.test(n) ? n + '.txt' : n; await saveBin(out, data, `Saved ${out} from the script.`); } catch (e) { console.warn(e); } } }
async function runPy(code, name) {
  sedRunning = true; runName = name || 'script.py'; problems.length = 0; if (cm) { sedDrawProblems(); sedMarks(); sedTray('terminal'); } sedOut(`> ${runName}`); const logN = $('#sedlog').childElementCount; let p;
  try { p = await ensurePy(); } catch (e) { pyStat('Python could not load here. Check the connection and try again.'); log('Python could not load: ' + e.message, true); sedRunning = false; return; }
  await ensureKernel().catch(() => null); try { await p.loadPackagesFromImports(code); } catch (e) {} pyStat('Running…'); const n0 = doc.objects.length;
  if (isLibScript(code)) { try { await libRun(code); pyStat(`Finished. ${doc.objects.length - n0} objects added.`); } catch (e) { if (e instanceof Cancel) { pyStat('Closed without adding anything.'); sedOut('Closed without adding anything.'); } else { log('The library script stopped: ' + String(e.message || e).trim().split('\n').pop(), true); pyStat('Script stopped with an error.'); } } finally { sedRunning = false; sedAway(false); commit(); } return; }
  try { p.globals.set('__am_src', code); p.globals.set('__am_name', runName); const ok = await p.runPythonAsync('import _amrun\nawait _amrun.run(__am_src, __am_name)'); const made = doc.objects.length - n0; if (ok && !made && $('#sedlog').childElementCount <= logN) sedOut('The script finished without drawing or printing anything. If it only defines functions, call one at the end, for example main().'); pyStat(ok ? `Finished. ${made} objects added.` : 'Script stopped with an error. See Problems.'); }
  catch (e) { log(String(e.message || e).trim().split('\n').slice(-3).join('\n'), true); pyStat('Script stopped with an error.'); }
  finally { sedRunning = false; sedAway(false); await scriptFiles(); commit(); if (n0 === 0 && doc.objects.length) zoomExtents(); }
}
// what scripts call to ask the user for input
const scriptAsk = async fn => { sedAway(true); try { return await fn(); } catch (e) { if (e instanceof Cancel) return null; throw e; } };
Object.assign(window.CADAPI, {
  getPoint: (msg, base) => scriptAsk(async () => { const b = base ? T(P3(base)) : null, r = await getPoint(String(msg || 'Pick a point'), b ? { base: b, preview: p => [[b, p]] } : {}); return r.pt ? A(r.pt) : null; }),
  getReal: (msg, d) => scriptAsk(async () => { const r = await ask({ kind: 'number', prompt: d == null ? String(msg) : `${msg} <${d}>`, def: d == null ? undefined : d, plain: true, okLabel: d == null ? 'Skip' : 'OK ' + d }); return r.num == null ? null : r.num; }),
  getString: (msg, d) => scriptAsk(async () => { const r = await ask({ kind: 'string', prompt: d == null ? String(msg) : `${msg} <${d}>`, okLabel: d == null ? 'Skip' : 'Use ' + d }); return r.str == null ? (d == null ? null : d) : r.str; }),
  getObjects: (msg, single) => scriptAsk(async () => { setSel([]); if (single) { for (;;) { const r = await getPoint(String(msg || 'Select object'), { enter: true, okLabel: 'Skip', nosnap: true }); if (!r.pt) return null; const s = toScreen(r.pt, av), id = pickObject(av, s.x, s.y, 16); if (id) return id; log('Nothing there. Pick an object.'); } } await ask({ kind: 'objects', prompt: String(msg || 'Select objects') }); const ids = [...sel]; setSel([]); return ids.length ? ids : null; }),
  addSpline: (pts, deg, interp) => addObj({ type: 'spline', pts: Array.from(pts).map(P3), deg: deg || 3, interp: !!interp }).id,
  addSphere: (c, r) => { if (!K) throw new Error('the solid kernel is not loaded'); c = P3(c); const m = K.Manifold.sphere(r, 48), t = m.translate(c), f = fromMan(t); m.delete(); t.delete(); return addObj({ type: 'mesh', data: putMesh(f), name: 'Sphere' }).id; },
  curvePts: id => { const o = byId(id); if (!isCurve(o)) return null; const l = tess(o).L[0]; return l.pts.map(A); },
  curveLen: id => { const o = byId(id); if (!isCurve(o)) return null; let L = 0; tess(o).L.forEach(l => { for (let i = 0; i < l.pts.length - 1; i++) L += l.pts[i].distanceTo(l.pts[i + 1]); if (l.closed) L += l.pts[l.pts.length - 1].distanceTo(l.pts[0]); }); return L; },
  byLayer: n => doc.objects.filter(o => o.layer === n).map(o => o.id), layers: () => doc.layers.map(l => l.name), exists: id => !!byId(id),
  hide: (ids, on) => { IDS(ids).forEach(id => { const o = byId(id); if (o) { if (on) o.hidden = true; else delete o.hidden; paint(id); } }); dirty = true; }
});
// more of what scripts can call
const PL = (x, y) => ({ x: x ? T(P3(x)).normalize() : V(1, 0, 0), y: y ? T(P3(y)).normalize() : V(0, 1, 0) });
const grpByName = (name, kind) => Object.keys(doc.groups).find(g => doc.groups[g].kind === kind && doc.groups[g].name === name);
Object.assign(window.CADAPI, {
  kind: id => { const o = byId(id); return o ? o.type : (doc.groups[id] && doc.groups[id].kind === 'block' ? 'block' : null); }, exists: id => !!byId(id) || !!doc.groups[id],
  addCircle: (c, r, x, y) => addObj(circleObj(T(P3(c)), r, PL(x, y))).id,
  addRect: (c, w, h, x, y) => { const p = PL(x, y), o = T(P3(c)); return addObj({ type: 'polyline', closed: true, pts: [o, o.clone().addScaledVector(p.x, w), o.clone().addScaledVector(p.x, w).addScaledVector(p.y, h), o.clone().addScaledVector(p.y, h)].map(A) }).id; },
  addCircle3: (a, b, c) => { const a0 = T(P3(a)), k = circle3(a0, T(P3(b)), T(P3(c))); if (!k) throw new Error('the three points are in a line'); const u = a0.clone().sub(k.c); return addObj({ type: 'circle', c: A(k.c), u: A(u), v: A(k.n.clone().cross(u)) }).id; },
  addArc: (c, x, y, r, a0, a1) => { const p = PL(x, y); let s = a0 * Math.PI / 180, e = a1 * Math.PI / 180; if (e < s) [s, e] = [e, s]; return addObj({ type: 'arc', c: P3(c), u: A(p.x.clone().multiplyScalar(r)), v: A(p.y.clone().multiplyScalar(r)), a0: s, a1: e }).id; },
  addArc3: (a, b, m) => { const pa = T(P3(a)), pb = T(P3(b)), pm = T(P3(m)), k = circle3(pa, pm, pb); if (!k) throw new Error('the three points are in a line'); const u = pa.clone().sub(k.c), v = k.n.clone().cross(u), ang = q => { const d = q.clone().sub(k.c); let x = Math.atan2(d.dot(v), d.dot(u)); if (x <= 1e-9) x += Math.PI * 2; return x; }; if (ang(pm) > ang(pb)) v.negate(); return addObj({ type: 'arc', c: A(k.c), u: A(u), v: A(v), a0: 0, a1: ang(pb) }).id; },
  addEllipse: (c, x, y, rx, ry) => { const p = PL(x, y), o = T(P3(c)), pts = []; for (let i = 0; i < 72; i++) { const t = i * Math.PI / 36; pts.push(A(o.clone().addScaledVector(p.x, rx * Math.cos(t)).addScaledVector(p.y, ry * Math.sin(t)))); } return addObj({ type: 'polyline', closed: true, pts }).id; },
  addText: (s, p, h, x, y) => { const q = PL(x, y); return addObj({ type: 'text', s: String(s), p: P3(p), h: +h || doc.dimH, x: A(q.x), y: A(q.y) }).id; },
  addMesh: f => addObj({ type: 'mesh', data: putMesh(new Float32Array(Array.from(f))), name: 'Mesh' }).id,
  addDim: (a, b, off, al) => { const pa = T(P3(a)), pb = T(P3(b)), po = T(P3(off)), o = al ? { type: 'dim', a: A(pa), b: A(pb), off: A(po), d: A(pb.clone().sub(pa).normalize()), n: [0, 0, 1] } : makeDim(pa, pb, po, CP[0]); ensureLayer('Dimensions', '#8a2be2'); o.layer = 'Dimensions'; return addObj(o).id; },
  rotate: (ids, c, deg, copy, axis) => { const M = rotM(T(P3(c)), axis ? T(P3(axis)).normalize() : V(0, 0, 1), deg); return copy ? cloneIds(IDS(ids), M) : (xformIds(IDS(ids), M), IDS(ids)); },
  scale: (ids, c, f, copy) => { c = P3(c); const s = typeof f === 'number' ? [f, f, f] : P3(f), M = trans(c).multiply(new THREE.Matrix4().makeScale(s[0], s[1], s[2])).multiply(trans(c.map(x => -x))); return copy ? cloneIds(IDS(ids), M) : (xformIds(IDS(ids), M), IDS(ids)); },
  xform: (ids, m, copy) => { const M = new THREE.Matrix4(); M.set(...Array.from(m)); return copy ? cloneIds(IDS(ids), M) : (xformIds(IDS(ids), M), IDS(ids)); },
  offset: (id, side, dist) => { const o = byId(id); if (!o) return null; if (o.type === 'circle') { const c = T(o.c), r = T(o.u).length(), nr = T(P3(side)).distanceTo(c) > r ? r + dist : r - dist; if (nr <= 0) return null; const k = nr / r; return addObj({ type: 'circle', c: o.c, u: A(T(o.u).multiplyScalar(k)), v: A(T(o.v).multiplyScalar(k)), layer: o.layer }).id; } return o.type === 'polyline' ? addObj(offsetPolyline(o, dist, T(P3(side)), V(0, 0, 1))).id : null; },
  join: (ids, del) => { const os = IDS(ids).map(byId).filter(o => o && o.type === 'polyline' && !o.closed); if (!os.length) return []; const ch = chainPts(os.map(o => ({ pts: o.pts.map(T), layer: o.layer }))); if (del) os.forEach(o => removeObj(o.id)); return ch.map(c => addObj({ type: 'polyline', pts: c.pts.map(A), closed: !!c.closed, layer: c.layer }).id); },
  explode: (ids, del) => { const out = []; IDS(ids).forEach(id => { const o = byId(id); if (!o || o.type !== 'polyline') return; const n = o.pts.length - (o.closed ? 0 : 1); for (let i = 0; i < n; i++) out.push(addObj({ type: 'polyline', pts: [o.pts[i], o.pts[(i + 1) % o.pts.length]], closed: false, layer: o.layer }).id); if (del) removeObj(id); }); return out; },
  closeCurve: id => { const o = byId(id); if (!o || o.type !== 'polyline' || o.pts.length < 3) return null; o.closed = true; touch(o); return id; },
  info: id => { const o = byId(id); if (!o) { const G = doc.groups[id]; return G ? { type: 'block', name: G.name, block: G.block || null, at: G.at || null } : null; }
    const r = { type: o.type, layer: o.layer, name: o.name || '', hidden: !!o.hidden, selected: sel.has(o.id), part: !!o.part, group: o.group && doc.groups[o.group] && doc.groups[o.group].kind !== 'block' ? doc.groups[o.group].name : null };
    if (o.type === 'circle' || o.type === 'arc') { r.c = o.c; r.r = T(o.u).length(); if (o.type === 'arc') { r.a0 = o.a0 * 180 / Math.PI; r.a1 = o.a1 * 180 / Math.PI; } } if (o.type === 'polyline' || o.type === 'spline') r.pts = o.pts; if (o.type === 'text') { r.text = o.s; r.p = o.p; r.h = o.h; } if (o.type === 'point') r.p = o.p; return r; },
  curveX: (a, b) => { const sg = id => { const o = byId(id), s = []; if (!isCurve(o)) return s; tess(o).L.forEach(l => { for (let i = 0; i < l.pts.length - 1; i++) s.push([l.pts[i], l.pts[i + 1]]); if (l.closed) s.push([l.pts[l.pts.length - 1], l.pts[0]]); }); return s; }; if (a === b) return []; const A_ = sg(a), B_ = sg(b), out = [];
    A_.forEach(s => B_.forEach(t => { const k = segX(s[0], s[1], t[0], t[1]); if (k != null) { const p = s[0].clone().lerp(s[1], k); if (!out.some(q => q.distanceTo(p) < 1e-4)) out.push(p); } })); return out.map(A); },
  area: id => { const o = byId(id); if (!o) return null; if (o.type === 'circle') return Math.PI * T(o.u).length() * T(o.v).length(); if (o.type === 'polyline' && o.closed) { const p = o.pts.map(T), n = V(); for (let i = 0; i < p.length; i++) n.add(p[i].clone().cross(p[(i + 1) % p.length])); return n.length() / 2; }
    if (isSolid(o)) { const P = o.type === 'mesh' ? meshWorld(o) : extrusionTris(o), a = V(), b = V(), c = V(); let s = 0; for (let i = 0; i < P.length; i += 9) { a.fromArray(P, i); b.fromArray(P, i + 3); c.fromArray(P, i + 6); s += b.sub(a).cross(c.sub(a)).length() / 2; } return s; } return null; },
  volume: id => { const o = byId(id); if (!isSolid(o) || !K) return null; let m = null; try { m = toMan(o); return m.volume(); } catch (e) { return null; } finally { if (m) try { m.delete(); } catch (e) {} } },
  centroid: id => { const o = byId(id); if (!o) return null; if (o.type === 'polyline' && o.closed && o.pts.length > 2) { const p = o.pts.map(T), n = newell(p), c = V(); let s = 0; for (let i = 1; i < p.length - 1; i++) { const w = p[i].clone().sub(p[0]).cross(p[i + 1].clone().sub(p[0])).dot(n) / 2; s += w; c.addScaledVector(p[0].clone().add(p[i]).add(p[i + 1]).multiplyScalar(1 / 3), w); } if (Math.abs(s) > 1e-12) return A(c.multiplyScalar(1 / s)); } if (o.type === 'circle' || o.type === 'arc') return o.c; const b = bboxOf([id]); return b.isEmpty() ? null : A(b.getCenter(V())); },
  divide: (id, n, len) => { const o = byId(id); if (!isCurve(o)) return null; const l = tess(o).L[0], p = l.pts.slice(); if (l.closed) p.push(l.pts[0]); const cum = [0]; for (let i = 1; i < p.length; i++) cum.push(cum[i - 1] + p[i].distanceTo(p[i - 1])); const tot = cum[cum.length - 1], stops = []; if (n > 0) for (let i = 0; i <= n; i++) stops.push(tot * i / n); else if (len > 0) for (let d = 0; d <= tot + 1e-9; d += len) stops.push(d); else return null;
    return stops.map(d => { let i = 1; while (i < cum.length - 1 && cum[i] < d) i++; const seg = cum[i] - cum[i - 1]; return A(p[i - 1].clone().lerp(p[i], seg > 0 ? (d - cum[i - 1]) / seg : 0)); }); },
  userText: (id, key, val) => { const o = byId(id); if (!o) return null; o.user = o.user || {}; if (val == null) return key == null ? Object.keys(o.user) : (key in o.user ? o.user[key] : null); if (val === '') delete o.user[key]; else o.user[key] = val; dirty = true; return true; },
  docText: (key, val) => { doc.user = doc.user || {}; if (val == null) return key == null ? Object.keys(doc.user) : (key in doc.user ? doc.user[key] : null); if (val === '') delete doc.user[key]; else doc.user[key] = val; dirty = true; return true; },
  layerProp: (name, color, vis) => { const l = doc.layers.find(l => l.name === name); if (!l) return null; const old = { color: l.color.toLowerCase(), visible: l.visible }; if (color) l.color = color; if (vis != null) l.visible = !!vis; if (color || vis != null) { dirty = true; repaintAll(); } return old; },
  textProp: (id, which, val) => { const o = byId(id); if (!o || o.type !== 'text') return null; const old = which === 'height' ? o.h : o.s; if (val != null) { if (which === 'height') o.h = +val; else o.s = String(val); touch(o); } return old; },
  group: (ids, name) => { name = name || 'Group' + doc.nextId; let g = grpByName(name, 'group'); if (!g) { g = 'g' + (doc.nextId++); doc.groups[g] = { kind: 'group', name }; } IDS(ids).forEach(id => { const o = byId(id); if (o) o.group = g; }); dirty = true; return name; },
  byGroup: name => { const g = grpByName(name, 'group'); return g ? doc.objects.filter(o => o.group === g).map(o => o.id) : []; },
  ungroup: name => { const g = grpByName(name, 'group'); if (!g) return false; doc.objects.forEach(o => { if (o.group === g) delete o.group; }); delete doc.groups[g]; dirty = true; return true; },
  groupNames: () => [...new Set(Object.values(doc.groups).filter(g => g.kind === 'group').map(g => g.name))],
  blockAdd: (ids, base, name, del) => { doc.blocks = doc.blocks || {}; name = name || 'Block ' + (Object.keys(doc.blocks).length + 1); const list = IDS(ids), objs = list.map(byId).filter(Boolean).map(o => { const c = JSON.parse(JSON.stringify(o)); delete c.id; delete c.group; return c; }); doc.blocks[name] = { base: P3(base), objs }; if (del) list.forEach(removeObj); dirty = true; return name; },
  blockInsert: (name, pt, sx, sy, sz, ang) => { const B = (doc.blocks || {})[name]; if (!B) throw new Error('there is no block named ' + name); const at = P3(pt), M = trans(at).multiply(new THREE.Matrix4().makeRotationZ(ang * Math.PI / 180)).multiply(new THREE.Matrix4().makeScale(sx, sy, sz)).multiply(trans(B.base.map(x => -x))), g = 'g' + (doc.nextId++); doc.groups[g] = { kind: 'block', name, block: name, at };
    B.objs.forEach(src => { const o = JSON.parse(JSON.stringify(src)); o.group = g; xform(o, M); addObj(o); }); return g; },
  blockNames: () => Object.keys(doc.blocks || {}), blockCount: name => ((doc.blocks || {})[name] || { objs: [] }).objs.length,
  blockInstances: name => Object.keys(doc.groups).filter(g => doc.groups[g].kind === 'block' && doc.groups[g].block === name && doc.objects.some(o => o.group === g)),
  blockExplode: g => { const ids = doc.objects.filter(o => o.group === g).map(o => o.id); ids.forEach(id => delete byId(id).group); delete doc.groups[g]; dirty = true; return ids; },
  blockDelete: name => { if (!(doc.blocks || {})[name]) return false; delete doc.blocks[name]; dirty = true; return true; },
  lastCreated: () => newIds.slice(), unselectIds: ids => setSel(IDS(ids), 'remove'), zoomSel: () => { if (sel.size) zoomExtents([...sel]); }, view: () => av.name,
  getOption: (msg, items) => scriptAsk(async () => { const r = await ask({ kind: 'option', prompt: String(msg), options: Array.from(items) }); return r.opt || null; }),
  command: macro => scriptAsk(async () => { const parts = String(macro).trim().split(/\s+/), key = resolveCmd(parts[0]); if (!key) { log('Unknown command: ' + parts[0], true); return false; } macroQ = parts.slice(1); newIds = []; try { await CMD[key].fn(); return true; } finally { macroQ = []; hideSizes(); } }),
  problem: (line, msg) => sedProblem(line, msg),
  fileName: (t, d) => scriptAsk(() => sedAsk(String(t), String(d || ''))),
  objColor: (id, c) => { const o = byId(id); if (!o) return null; const old = o.color || (layerBy(o.layer) || {}).color || '#000000'; if (c != null) { o.color = c; touch(o); } return old.toLowerCase(); },
  leaveGroup: ids => { let n = 0; IDS(ids).forEach(id => { const o = byId(id); if (o && o.group) { delete o.group; n++; } }); if (n) dirty = true; return n; },
  layerMore: (name, k, v) => { const l = layerBy(name); if (!l) return null; if (k === 'pw') { const old = l.pw || 0; if (v != null) { l.pw = +v; dirty = true; } return old; } const old = l.ltype || 'Continuous'; if (v != null) { const t = Object.keys(LTYPES).find(q => q.toLowerCase() === String(v).toLowerCase()); if (!t) log(`Line type ${v} is not available here, so ${name} keeps ${old}.`); else { l.ltype = t; dirty = true; rebuildAll(); refreshLayers(); } } return old; },
  purgeLayer: name => { const l = layerBy(name); if (!l || doc.current === name) return false; doc.objects.filter(o => o.layer === name).map(o => o.id).forEach(removeObj); doc.layers = doc.layers.filter(q => q !== l); dirty = true; refreshLayers(); draw(); return true; },
  blockSample: name => { const g = Object.keys(doc.groups).find(g => doc.groups[g].kind === 'block' && doc.groups[g].block === name); return g ? doc.objects.filter(o => o.group === g).map(o => o.id) : []; },
  setView: name => { const old = av.name; if (name) { const v = views.find(q => q.name.toLowerCase() === String(name).toLowerCase()); if (v) { if (isMax()) maximize(v, true); else setActive(v); } } return old; },
  display: (name, mode) => { const v = views.find(q => name && q.name === name) || av, M = { wireframe: 'Wireframe', shaded: 'Shaded', rendered: 'Rendered', ghosted: 'Ghosted', xray: 'X-Ray', technical: 'Technical' }, old = M[v.display] || 'Shaded'; if (mode) { const k = String(mode).toLowerCase().replace(/[^a-z]/g, ''); if (M[k]) { v.display = k; if (v === av) $('#dispsel').value = k; draw(); } } return old; },
  camera: (name, c, t) => { const v = views.find(q => name && q.name === name) || av; if (t) v.target.fromArray(P3(t)); if (c && !v.ortho) { const d = T(P3(c)).sub(v.target), L = d.length(); if (L > 1e-6) { v.dirv = v.upv = null; v.dist = Math.max(2, L); v.ph = Math.max(-1.5, Math.min(1.5, Math.asin(d.z / L))); v.th = Math.atan2(d.y, d.x); } } updateCam(v); draw(); return [A(v.cam.position), A(v.target)]; },
  zoomBox: (a, b) => zoomExtents(null, new THREE.Box3(T(P3(a)), T(P3(b)))),
  cplane: (name, p) => { const v = views.find(q => name && q.name === name) || av, old = [A(v.cp.o || V()), A(v.cp.x), A(v.cp.y)]; if (p) { const q = Array.from(p), x = T(P3(q[1])).normalize(), y = T(P3(q[2])).normalize(); v.cp = { o: T(P3(q[0])), x, y, n: x.clone().cross(y).normalize() }; draw(); } return old; }
});

/* ---------- options ---------- */
const bgFor = m => (st.opt && (st.opt['bg_' + m] || st.opt.bg)) || '';
const COL_DEF = { bg: '#bdbdbd', colMajor: '#868686', gridColor: '#a3a3a3', axX: '#c0392b', axY: '#2e9e4f', ucX: '#c62828', ucY: '#1f7a2e', ucZ: '#1d4fc4', selColor: '#ffd400', lockColor: '#77797d', newLayer: '#3366cc', feedback: '#111111', vtOn: '#2c5cc5', vtOff: '#2b2b2b', gmX: '#d6362b', gmY: '#2e9e4f', gmZ: '#2f6fde', cmdBg: '#232323', cmdFg: '#f0f0f0', acHi: '#2c5cc5' };
const colr = k => (st.opt && st.opt[k]) || (k === 'cmdBg' || k === 'cmdFg' || k === 'vtOff' ? '' : COL_DEF[k]);
const OPT_DEF = { v: 2, dynText: false, zoomStep: 20, aliasSeen: '', bg_wireframe: '', bg_shaded: '', bg_rendered: '', bg_ghosted: '', bg_xray: '', bg_technical: '', extDel: false, colMajor: '', axX: '', axY: '', ucX: '', ucY: '', ucZ: '', lockColor: '', newLayer: '', feedback: '', vtOn: '', vtOff: '', gmX: '', gmY: '', gmZ: '', cmdBg: '', cmdFg: '', acHi: '', autoCmd: true, showMenu: true, showTabs: true, showTools: true, showOsnap: true, showStatus: true, showTitles: true, showVTabs: true, showCube: true, showAxis: true, dragMove: false, uiLight: false, prec: 32, gridExtent: 120, gridStep: 2, gridMajor: 6, showGrid: true, showAxes: true, snapStep: 0.25, bg: '', gridColor: '', selColor: '', cmdFont: 14, wheelReverse: false, rightClickRepeat: true, pickTol: 9, rotStyle: 'world', rotReverse: false, rotStep: 5, cloudPt: 2, polarAngle: 45, polarDist: 0,
  aliases: { M: 'Move', PL: 'Polyline', U: 'Undo', Z: 'Zoom', ZE: 'ZoomExtents', ZEA: 'ZoomExtents', ZS: 'ZoomSelected', O: 'Ortho', S: 'Snap' },
  fkeys: { F1: '', F2: 'CommandHistory', F3: 'Properties', F4: '', F5: '', F6: 'PointsOn', F7: 'Grid', F8: 'Ortho', F9: 'Snap', F10: 'Polar', F11: 'PointsOff', F12: '' } };
function loadOpt() { let o = {}; try { o = JSON.parse(localStorage.getItem('amario-cad-options') || '{}') || {}; } catch (e) {} if (!(o.v >= 2) && o.fkeys) { if (o.fkeys.F10 === 'PointsOn') o.fkeys.F10 = 'Polar'; if (!o.fkeys.F6) o.fkeys.F6 = 'PointsOn'; } o.v = 2; const d = JSON.parse(JSON.stringify(OPT_DEF)), r = Object.assign({}, d, o); r.aliases = Object.assign({}, o.aliases || d.aliases); r.fkeys = Object.assign({}, d.fkeys, o.fkeys || {}); return r; }
st.opt = loadOpt();
function applyLook() { const O = st.opt, R = document.documentElement, set = (n, v) => v ? R.style.setProperty(n, v) : R.style.removeProperty(n); R.classList.toggle('light', !!O.uiLight); set('--ucx', O.ucX); set('--ucy', O.ucY); set('--ucz', O.ucZ); set('--vton', O.vtOn); set('--vtoff', O.vtOff); set('--cmdbg', O.cmdBg); set('--cmdfg', O.cmdFg); set('--achi', O.acHi);
  [['showMenu', 'nomenu'], ['showTabs', 'noribbon'], ['showTools', 'notoolbar'], ['showOsnap', 'noosnap'], ['showStatus', 'nostatus'], ['showTitles', 'notitles'], ['showVTabs', 'novtabs'], ['showCube', 'nocube'], ['showAxis', 'noaxis']].forEach(([k, c]) => R.classList.toggle(c, O[k] === false)); }
function applyOptions() { const O = st.opt; applyLook(); if (O.rotStyle !== 'view') views.forEach(v => { if (v.dirv) { v.th = Math.atan2(v.dirv.y, v.dirv.x); v.ph = Math.asin(Math.max(-1, Math.min(1, v.dirv.z))); v.dirv = v.upv = null; } }); st.snapStep = +O.snapStep || 0.25; st.grid = O.showGrid !== false; cmdEl.style.fontSize = (Math.max(10, Math.min(28, +O.cmdFont || 14))) + 'px'; buildGrids(); rebuildAll(); refreshPanels(); syncStatus(); }
function submitMacro(m) { const parts = macroClean(m).split(/\s+/); if (!parts[0] || !resolveCmd(parts[0])) return log('Unknown command: ' + m, true); cancel(); setTimeout(() => { macroQ = parts.slice(1); run(parts[0]).catch(() => {}); }, 0); }
def('Properties', async () => openTab('props')); CMD.properties.quiet = true;
let optD = null, optPage = 'Annotation Styles';
const OPT_TREE = [['Document Properties', [['Annotation Styles', 'styles', 'styles'], ['Document User Text', 'usertext'], ['Grid', [['chk', 'showGrid', 'Show grid lines'], ['chk', 'showAxes', 'Show grid axes'], ['len', 'gridExtent', 'Grid line extents'], ['len', 'gridStep', 'Minor grid lines every'], ['int', 'gridMajor', 'Major lines every (minor lines)'], ['len', 'snapStep', 'Snap spacing']]], ['Notes', 'notes'], ['Units', [['info', 'Model units', 'Inches'], ['sel', 'prec', 'Distance display', [[16, 'Fractions to 1/16'], [32, 'Fractions to 1/32'], [64, 'Fractions to 1/64'], [0, 'Decimal, 3 places']]], ['info', 'Absolute tolerance', '0.001 inch'], ['info', 'Angle tolerance', '1 degree']]]]],
  ['Program Options', [['Aliases', 'aliases'], ['Appearance', [['head', '', 'Command prompt'], ['int', 'cmdFont', 'Text size (pixels)'], ['col', 'cmdBg', 'Background'], ['col', 'cmdFg', 'Text color'], ['col', 'acHi', 'Highlighted command'], ['chk', 'autoCmd', 'Autocomplete commands'], ['head', '', 'Show the following items'], ['chk', 'showMenu', 'Menu'], ['chk', 'showTabs', 'Toolbar tabs'], ['chk', 'showTools', 'Left tools'], ['chk', 'showOsnap', 'Osnap panel'], ['chk', 'showStatus', 'Status bar'], ['chk', 'showTitles', 'Viewport titles'], ['chk', 'showVTabs', 'Viewport tabs'], ['chk', 'showCube', 'View cube'], ['chk', 'showAxis', 'World axis icon in the corner'], ['head', '', 'Point clouds'], ['int', 'cloudPt', 'Point size (pixels)']],
      [['Colors', [['theme'], ['head', '', 'Background for one display mode'], ['col', 'bg_wireframe', 'Wireframe'], ['col', 'bg_shaded', 'Shaded'], ['col', 'bg_rendered', 'Rendered'], ['col', 'bg_ghosted', 'Ghosted'], ['col', 'bg_xray', 'X-Ray'], ['col', 'bg_technical', 'Technical'], ['head', '', 'Viewport colors'], ['col', 'bg', 'Background, all display modes'], ['col', 'colMajor', 'Major grid line'], ['col', 'gridColor', 'Minor grid line'], ['col', 'axX', 'X-axis line'], ['col', 'axY', 'Y-axis line'], ['col', 'ucX', 'World origin icon X'], ['col', 'ucY', 'World origin icon Y'], ['col', 'ucZ', 'World origin icon Z'], ['head', '', 'Object display'], ['col', 'selColor', 'Selected objects'], ['col', 'lockColor', 'Locked objects'], ['col', 'newLayer', 'New layer'], ['head', '', 'Interface objects'], ['col', 'feedback', 'Feedback (lines while drawing)'], ['head', '', 'General'], ['col', 'vtOn', 'Active viewport title'], ['col', 'vtOff', 'Inactive viewport title'], ['head', '', 'Widget colors'], ['col', 'gmX', 'Gumball X'], ['col', 'gmY', 'Gumball Y'], ['col', 'gmZ', 'Gumball Z']]]]], ['General', 'general'], ['Keyboard', 'fkeys'],
    ['Modeling Aids', [['chk', 'm_gridSnap', 'Grid snap'], ['chk', 'm_ortho', 'Ortho (lock to the axes)'], ['chk', 'm_polar', 'Polar tracking'], ['sel', 'polarAngle', 'Polar angle increment', [[90, '90°'], [45, '45°'], [30, '30°'], [22.5, '22.5°'], [15, '15°'], [10, '10°'], [5, '5°']]], ['len0', 'polarDist', 'Polar distance (0 uses the snap spacing)'], ['chk', 'm_osnap', 'Object snaps'], ['head', '', 'Size boxes at the cursor'], ['chk', 'dynText', 'Show the description beside the boxes'], ['head', '', 'Extrude'], ['chk', 'extDel', 'Delete the original curve after extruding']], [['Object Snaps', ['End', 'Near', 'Point', 'Mid', 'Cen', 'Int', 'Perp', 'Tan', 'Quad', 'Origin'].map(k => ['chk', 's_' + k, 'Snap to ' + k])]]],
    ['Mouse', [['chk', 'dragMove', 'Dragging an object with the left button moves it'], ['chk', 'rightClickRepeat', 'Right mouse button repeats the last command'], ['chk', 'wheelReverse', 'Reverse the zoom direction of the wheel'], ['int', 'zoomStep', 'Zoom per wheel click (percent)'], ['int', 'pickTol', 'Pick box size (pixels)']]], ['Selection Menu', [['chk', 'm_selMenu', 'Ask which object when a click could mean several']]], ['View', [['sel', 'rotStyle', 'Rotate', [['world', 'Around world axes'], ['view', 'Relative to view']]], ['chk', 'rotReverse', 'Reverse rotate direction'], ['int', 'rotStep', 'Rotation step for arrow keys and Shift + wheel (degrees)']]]]]];
const optOpen = new Set();
function optDraw() {
  const nav = $('#optnav'), pg = $('#optpage'), top = nav.scrollTop; $('#optstore').append($('#optreset'), $('#optexport'), $('#optimport')); $('#optpagereset').hidden = true; nav.textContent = ''; pg.textContent = ''; pg.className = ''; let cur = null; const P = [];
  OPT_TREE.forEach(([head, pages]) => { const h = document.createElement('div'); h.className = 'opthead'; h.textContent = head; nav.appendChild(h); pages.forEach(([t, spec, kids]) => { const ks = kids === 'styles' ? optD.styles.map(s => ['style:' + s.id, 'style', null, s]) : kids || []; if (ks.some(k => k[0] === optPage)) optOpen.add(t); const line = document.createElement('div'); line.className = 'optline'; const tw = document.createElement('button'); tw.type = 'button'; tw.className = 'tw' + (optOpen.has(t) ? ' open' : ''); tw.textContent = ks.length ? '›' : ''; if (ks.length) { tw.setAttribute('aria-label', (optOpen.has(t) ? 'Collapse ' : 'Expand ') + t); tw.onclick = () => { optOpen.has(t) ? optOpen.delete(t) : optOpen.add(t); if (ks.some(k => k[0] === optPage)) optPage = t; optDraw(); }; } else { tw.tabIndex = -1; tw.setAttribute('aria-hidden', 'true'); }
      const mk = (key, label, sub, rec) => { P.push(rec); const b = document.createElement('button'); b.type = 'button'; b.textContent = label; b.className = 'pgb' + (sub ? ' sub' : '') + (key === optPage ? ' on' : ''); if (key === optPage) { cur = rec; b.setAttribute('aria-current', 'page'); } b.onclick = () => { optPage = key; optDraw(); }; return b; };
      line.append(tw, mk(t, t, false, [t, spec])); if (t === optPage) line.classList.add('on'); nav.appendChild(line); if (optOpen.has(t)) ks.forEach(k => { const l2 = document.createElement('div'); l2.className = 'optline' + (k[0] === optPage ? ' on' : ''); l2.appendChild(mk(k[0], k[3] ? k[3].name : k[0], true, [k[3] ? k[3].name : k[0], k[1], k[3]])); nav.appendChild(l2); }); }); });
  nav.scrollTop = top; if (!cur) { cur = P[0]; optPage = P[0][0]; nav.querySelector('.optline').classList.add('on'); } const [title, spec, style] = cur;
  const row = (label, ctl) => { const r = document.createElement('div'); r.className = 'row'; const l = document.createElement('label'); l.textContent = label; if (ctl.id) l.htmlFor = ctl.id; r.appendChild(l); r.appendChild(ctl); pg.appendChild(r); return r; };
  const btn = (t, fn, dis) => { const b = document.createElement('button'); b.type = 'button'; b.className = 'btn'; b.textContent = t; b.disabled = !!dis; b.onclick = fn; return b; }, box = document.createElement('div');
  if (spec === 'styles') { pg.className = 'split'; box.className = 'opttable'; box.innerHTML = '<div class="th"><span>Current</span><span>Annotation styles</span></div>'; if (!optD.styles.some(s => s.id === optD.stySel)) optD.stySel = optD.style;
    optD.styles.forEach(s => { const r = document.createElement('div'); r.className = 'tr' + (s.id === optD.stySel ? ' on' : ''); const c = document.createElement('input'); c.type = 'radio'; c.name = 'optsty'; c.checked = s.id === optD.style; c.setAttribute('aria-label', 'Use ' + s.name + ' for new dimensions'); c.onchange = () => { optD.style = optD.stySel = s.id; optDraw(); }; const n = document.createElement('button'); n.type = 'button'; n.textContent = s.name; n.onclick = () => { optD.stySel = s.id; optDraw(); }; n.ondblclick = () => { optPage = 'style:' + s.id; optDraw(); }; r.append(c, n); box.appendChild(r); });
    const side = document.createElement('div'); side.className = 'optbtns'; const pick = () => optD.styles.find(s => s.id === optD.stySel);
    side.append(btn('New…', () => { let n = 1; while (optD.styles.some(s => s.id === 's' + n)) n++; const b = Object.assign({}, pick(), { id: 's' + n, name: pick().name + ' copy' }); optD.styles.push(b); optPage = 'style:' + b.id; optDraw(); }), btn('Edit…', () => { optPage = 'style:' + optD.stySel; optDraw(); }), btn('Delete…', () => { optD.styles = optD.styles.filter(s => s.id !== optD.stySel); optDraw(); }, optD.stySel === optD.style));
    const note = document.createElement('p'); note.className = 'note'; note.textContent = 'New dimensions use the current style. Dimensions already drawn keep theirs. The current style cannot be deleted.'; side.appendChild(note); pg.append(box, side); return; }
  const h = document.createElement('h3'); h.textContent = title; pg.appendChild(h);
  if (spec === 'style') { const inp = (label, val, fn) => { const i = document.createElement('input'); i.type = 'text'; i.id = 'sty-' + label.replace(/\W/g, ''); i.value = val; i.onchange = () => { fn(i.value, i); optDraw(); }; row(label, i); }, sl = (label, items, val, fn) => { const s = document.createElement('select'); s.id = 'sty-' + label.replace(/\W/g, ''); items.forEach(([v, t]) => { const o = document.createElement('option'); o.value = v; o.textContent = t; o.selected = String(v) === String(val); s.appendChild(o); }); s.onchange = () => { fn(s.value); optDraw(); }; row(label, s); };
    inp('Style name', style.name, v => { if (v.trim()) style.name = v.trim(); }); sl('Length units', STY_UNITS, style.units, v => { style.units = v; style.prec = ({ frac: 32, dec: 3, ftin: 16, ftdec: 2, mm: 1 })[v]; });
    sl('Precision', style.units === 'frac' || style.units === 'ftin' ? [[8, '1/8'], [16, '1/16'], [32, '1/32'], [64, '1/64']] : [[0, '1'], [1, '0.1'], [2, '0.01'], [3, '0.001'], [4, '0.0001']], style.prec, v => { style.prec = +v; }); inp('Text height', fmt(style.h).replace('"', ''), v => { const n = parseLen(v); if (n > 0) style.h = n; }); sl('Arrowheads', STY_ARROWS, style.arrow, v => { style.arrow = v; });
    const ex = document.createElement('output'); ex.textContent = fmtStyle(34.5, style) + '     ' + fmtStyle(5.75, style); row('Example: 34 1/2 and 5 3/4', ex); return; }
  if (spec === 'notes') { const t = document.createElement('textarea'); t.className = 'optnotes'; t.setAttribute('aria-label', 'Notes'); t.value = optD.notes; t.oninput = () => { optD.notes = t.value; }; pg.appendChild(t); return; }
  if (spec === 'usertext') { box.className = 'opttab'; optD.user.forEach((kv, i) => { const mk = (j, l) => { const a = document.createElement('input'); a.type = 'text'; a.value = kv[j]; a.placeholder = l; a.setAttribute('aria-label', l); a.onchange = () => { kv[j] = a.value; }; return a; }; box.append(mk(0, 'Key'), mk(1, 'Value'), btn('Remove', () => { optD.user.splice(i, 1); optDraw(); })); }); const n = document.createElement('p'); n.className = 'note'; n.textContent = 'Values stored in this drawing. Scripts read them with rs.GetDocumentUserText.'; pg.append(n, box, btn('New', () => { optD.user.push(['', '']); optDraw(); })); return; }
  if (spec === 'general') { const n = document.createElement('p'); n.className = 'note'; n.textContent = 'Options are kept in this browser. Export them to use the same setup on another computer or phone.'; box.className = 'btns'; box.append($('#optexport'), $('#optimport'), $('#optreset')); pg.append(n, box); return; }
  if (spec === 'aliases' || spec === 'fkeys') {
    const note = document.createElement('p'); note.className = 'note'; note.textContent = spec === 'aliases' ? 'Type an alias on the command line to run its command. A macro can include answers, for example: Box 0,0 24 12 3/4' : 'Commands run by the function keys. Leave one empty to do nothing.'; pg.appendChild(note);
    const tb = document.createElement('div'); tb.className = 'opttab'; pg.appendChild(tb);
    (spec === 'aliases' ? Object.keys(optD[spec]).sort((p, q) => !optD[spec][q] - !optD[spec][p] || p.localeCompare(q)) : Object.keys(optD[spec])).forEach(k => { const a = document.createElement('input'); a.type = 'text'; a.value = k; a.setAttribute('aria-label', 'Name'); a.readOnly = spec === 'fkeys'; const m = document.createElement('input'); m.type = 'text'; m.value = optD[spec][k]; m.setAttribute('aria-label', 'Command macro for ' + k);
      m.onchange = () => { optD[spec][a.value.trim().toUpperCase() || k] = m.value.trim(); }; a.onchange = () => { const nk = a.value.trim().toUpperCase(); if (!nk || nk === k) return; optD[spec][nk] = optD[spec][k]; delete optD[spec][k]; optDraw(); };
      tb.appendChild(a); tb.appendChild(m); if (spec === 'aliases') { const x = document.createElement('button'); x.type = 'button'; x.className = 'btn'; x.textContent = 'Remove'; x.onclick = () => { delete optD[spec][k]; optDraw(); }; tb.appendChild(x); } else tb.appendChild(document.createElement('span')); });
    if (spec === 'aliases') { const add = document.createElement('button'); add.type = 'button'; add.className = 'btn'; add.textContent = 'New alias'; add.onclick = () => { let n = 1; while (optD.aliases['NEW' + n] !== undefined) n++; optD.aliases['NEW' + n] = ''; optDraw(); }; const imp = document.createElement('button'); imp.type = 'button'; imp.className = 'btn'; imp.textContent = 'Import aliases from Rhino…'; imp.onclick = () => $('#aliasfile').click(); const w = document.createElement('div'); w.className = 'btns'; w.appendChild(add); w.appendChild(imp); pg.appendChild(w); }
    return; }
  $('#optpagereset').hidden = false; $('#optpagereset').onclick = () => { spec.forEach(q => { const k = q[1]; if (k && k in OPT_DEF) optD[k] = OPT_DEF[k]; else if (k === 'm_ortho' || k === 'm_polar' || k === 's_Tan' || k === 's_Near') optD[k] = false; else if (k && /^[ms]_/.test(k)) optD[k] = true; }); if (spec[0][0] === 'theme') { optD.themeCustom = false; optD.uiLight = false; } optDraw(); };
  spec.forEach(([kind, key, label, items], n) => { const id = 'opt-' + optPage.replace(/\W/g, '') + '-' + n;
    if (kind === 'head') { const g = document.createElement('h4'); g.textContent = label; pg.appendChild(g); return; }
    if (kind === 'theme') { const keys = spec.filter(q => q[0] === 'col').map(q => q[1]), custom = optD.themeCustom || keys.some(q => optD[q]), cur = custom ? 'Custom' : optD.uiLight ? 'Light' : 'Dark'; ['Dark', 'Light', 'Custom'].forEach(t => { const l = document.createElement('label'), r = document.createElement('input'); l.className = 'opttheme'; r.type = 'radio'; r.name = 'opttheme'; r.checked = t === cur; r.onchange = () => { optD.themeCustom = t === 'Custom'; if (t !== 'Custom') { optD.uiLight = t === 'Light'; keys.forEach(q => { optD[q] = ''; }); } optDraw(); }; l.append(r, t); pg.appendChild(l); }); return; }
    if (kind === 'info') { const s = document.createElement('span'); s.textContent = label; row(key, s); return; }
    if (kind === 'chk') { const c = document.createElement('input'); c.type = 'checkbox'; c.id = id; c.checked = optD[key] !== false && !!optD[key]; c.onchange = () => { optD[key] = c.checked; }; const r = row(label, c); r.classList.add('chkrow'); return; }
    if (kind === 'sel') { const s = document.createElement('select'); s.id = id; items.forEach(([v, t]) => { const o = document.createElement('option'); o.value = v; o.textContent = t; if (String(optD[key]) === String(v)) o.selected = true; s.appendChild(o); }); s.onchange = () => { optD[key] = isNaN(+s.value) ? s.value : +s.value; }; row(label, s); return; }
    if (kind === 'col') { const c = document.createElement('input'); c.type = 'color'; c.id = id; c.className = 'swatch'; c.value = optD[key] || (/^bg_/.test(key) ? optD.bg || COL_DEF.bg : COL_DEF[key]); c.oninput = () => { optD[key] = c.value; }; c.onchange = () => { optD[key] = c.value; optDraw(); }; row(label, c); return; }
    const isLen = kind === 'len' || kind === 'len0', show = () => isLen ? fmt(+optD[key]).replace('"', '') : String(optD[key]), i = document.createElement('input'); i.type = 'text'; i.id = id; i.value = show(); i.onchange = () => { const v = isLen ? parseLen(i.value) : parseInt(i.value); if (v > 0 || (kind === 'len0' && v === 0)) optD[key] = v; else i.value = show(); }; row(label, i); });
}
function openOptions() { $('#optmsg').textContent = ''; optD = JSON.parse(JSON.stringify(st.opt)); optD.styles = JSON.parse(JSON.stringify(styles())); optD.style = optD.stySel = curStyle().id; optD.notes = doc.notes || ''; optD.user = Object.entries(doc.user || {}).map(([k, v]) => [k, String(v)]); optD.m_selMenu = !!st.selMenu; optD.m_gridSnap = st.gridSnap; optD.m_ortho = st.ortho; optD.m_polar = !!st.polar; optD.m_osnap = st.osnap; Object.keys(st.snaps).forEach(k => optD['s_' + k] = st.snaps[k]); optBase = JSON.stringify(optD); optShown = false; optDraw(); $('#optdlg').style.cssText = ''; $('#optdlg').showModal(); }
let optBase = '', optShown = false;
function optPut(src, save) { const D = JSON.parse(JSON.stringify(src)); { const was = JSON.stringify([doc.styles, doc.style, doc.notes || '', doc.user || {}]); doc.styles = D.styles; doc.style = D.style; doc.dimH = curStyle().h; const u = {}; D.user.forEach(([k, v]) => { if (k.trim()) u[k.trim()] = v; }); if (Object.keys(u).length || doc.user) doc.user = u; if (D.notes || doc.notes) doc.notes = D.notes; if (JSON.stringify([doc.styles, doc.style, doc.notes || '', doc.user || {}]) !== was && save) dirty = true; tcache.clear(); } st.selMenu = !!D.m_selMenu; try { localStorage.setItem('amario-cad-selmenu', st.selMenu ? '1' : '0'); } catch (e) {} st.gridSnap = !!D.m_gridSnap; st.ortho = !!D.m_ortho; st.polar = !!D.m_polar && !st.ortho; st.osnap = !!D.m_osnap; Object.keys(st.snaps).forEach(k => st.snaps[k] = !!D['s_' + k]);
  const o = {}; Object.keys(OPT_DEF).forEach(k => o[k] = D[k]); Object.keys(o.aliases).forEach(k => { if (!o.aliases[k]) delete o.aliases[k]; }); st.opt = o; if (save) try { localStorage.setItem('amario-cad-options', JSON.stringify(o)); } catch (e) {} applyOptions(); }
const optClean = j => { const o = JSON.parse(j); delete o.stySel; delete o.themeCustom; return JSON.stringify(o); }, optChanged = () => optClean(JSON.stringify(optD)) !== optClean(optBase);
function optFlush() { const f = document.activeElement; if (f && f.closest('#optpage') && f.blur) f.blur(); }
function closeOptions(ok) { optFlush(); $('#optdlg').close(); if (!ok) { if (optShown) optPut(JSON.parse(optBase), false); return; } if (optShown) optPut(JSON.parse(optBase), false); optPut(optD, true); commit(); log('Options saved.'); }
const askDlg = document.createElement('dialog'); askDlg.id = 'askdlg'; askDlg.innerHTML = '<h2>Save changes to the options?</h2><p class="note">You changed some options and have not saved them.</p><div class="btns"><button type="button" class="btn pri" autofocus>Save changes</button><button type="button" class="btn">Discard</button><button type="button" class="btn">Keep editing</button></div>'; document.body.appendChild(askDlg); { const [sv, ds, kp] = askDlg.querySelectorAll('button'); sv.onclick = () => { askDlg.close(); closeOptions(true); }; ds.onclick = () => { askDlg.close(); closeOptions(false); }; kp.onclick = () => askDlg.close(); }
function askCloseOptions() { optFlush(); if (optChanged()) askDlg.showModal(); else closeOptions(false); }
$('#optapply').onclick = () => { optFlush(); optPut(optD, false); optShown = true; $('#optmsg').textContent = 'Showing your changes. OK saves them, Cancel puts everything back.'; };
{ const hd = $('#optdlg>header'); hd.onpointerdown = e => { if (e.target.closest('button')) return; const d = $('#optdlg'), r = d.getBoundingClientRect(), ox = e.clientX - r.left, oy = e.clientY - r.top; hd.setPointerCapture(e.pointerId); hd.onpointermove = q => { d.style.margin = '0'; d.style.left = Math.max(80 - r.width, Math.min(innerWidth - 80, q.clientX - ox)) + 'px'; d.style.top = Math.max(0, Math.min(innerHeight - 40, q.clientY - oy)) + 'px'; }; hd.onpointerup = () => { hd.onpointermove = null; }; }; }
$('#opthelp').onclick = () => showHelp('Mouse and keys', MOUSE_HELP); $('#optx').onclick = askCloseOptions; $('#optok').onclick = () => closeOptions(true); $('#optcancel').onclick = () => closeOptions(false); $('#optdlg').oncancel = e => { e.preventDefault(); askCloseOptions(); };
$('#optreset').onclick = () => { const keep = { m_selMenu: true, s_Point: true, s_Origin: true, m_gridSnap: true, m_ortho: false, m_polar: false, m_osnap: true }; optD = Object.assign({}, optD, JSON.parse(JSON.stringify(OPT_DEF)), keep); ['End', 'Mid', 'Cen', 'Quad', 'Int', 'Perp'].forEach(k => optD['s_' + k] = true); optD.s_Tan = optD.s_Near = false; optDraw(); };
def('Options', async () => openOptions(), ['documentproperties', 'docprops', 'settings', 'preferences']); CMD.options.quiet = true;

/* ---------- point clouds, view rotation, importing settings ---------- */
function cloudTess(o, t) { const P = meshWorld(o), v = V(), bb = new THREE.Box3(); t.P = P; t.bb = bb; t.noLine = true; for (let i = 0; i < P.length; i += 3) bb.expandByPoint(v.set(P[i], P[i + 1], P[i + 2])); if (P.length / 3 <= 20000) for (let i = 0; i < P.length; i += 3) t.ends.push(V(P[i], P[i + 1], P[i + 2])); }
function makeCloud(f, colors, name) { const o = { type: 'cloud', data: putMesh(f instanceof Float32Array ? f : new Float32Array(f)), name: name || 'Point cloud' }; if (colors && colors.length === f.length) o.cdata = putMesh(colors instanceof Float32Array ? colors : new Float32Array(colors)); return o; }
const SCAN_UNITS = { Meters: 39.37007874, Feet: 12, Inches: 1, Millimeters: 1 / 25.4 };
async function askScanUnits(name, count, first) { const L = [first, ...Object.keys(SCAN_UNITS).filter(k => k !== first)], r = await ask({ kind: 'option', prompt: `${name} has ${count} points. What units is the scan in? Enter means ${first.toLowerCase()}`, options: L, enter: true }); return SCAN_UNITS[r.opt || first]; }
async function parsePoints(file, name, ext) {
  const headB = new Uint8Array(await file.slice(0, 262144).arrayBuffer()), head = new TextDecoder('latin1').decode(headB).split(/\r?\n|\r/); if (headB.length === 262144) head.pop(); const nums = l => l.trim().split(/[\s,;]+/).map(Number), rows = head.map(nums).filter(p => p.length >= 3 && !p.slice(0, 3).some(isNaN)); if (!rows.length) throw new Error('no lines with x, y and z were found');
  const first = nums(head.find(l => l.trim()) || ''), given = first.length === 1 && first[0] > 1 ? first[0] : 0, est = headB.length < 262144 ? rows.length : Math.round(file.size / (headB.length / Math.max(1, head.length))), total = given || est, stride = Math.max(1, Math.ceil(total / 3e6)), cols = rows[Math.min(rows.length - 1, 5)].length;
  const u = await askScanUnits(name, (given || headB.length < 262144 ? '' : 'about ') + total.toLocaleString(), ext === 'pts' ? 'Meters' : 'Inches'), ci = cols >= 7 ? 4 : cols === 6 ? 3 : -1, ii = cols === 4 || cols === 5 ? 3 : -1;
  let cap = Math.min(3e6, Math.ceil(total / stride)) + 1000, P = new Float64Array(cap * 3), C = ci >= 0 || ii >= 0 ? new Float32Array(cap * 3) : null, n = 0, line = 0, maxc = 0, lo = Infinity, hi = -Infinity, seen = 0, tick = performance.now(); const val = new Float64Array(8);
  // numbers straight from the bytes: far faster than cutting text into strings
  const row = (B, i, e) => { let k = 0; while (i < e && k < 8) { let c = B[i]; while (i < e && (c === 32 || c === 9 || c === 44 || c === 59 || c === 13)) c = B[++i]; if (i >= e) break; let s0 = 1, m = 0, d = 0, any = false; if (c === 45) { s0 = -1; c = B[++i]; } else if (c === 43) c = B[++i]; while (i < e && c >= 48 && c <= 57) { m = m * 10 + c - 48; any = true; c = B[++i]; } if (c === 46 && i < e) { c = B[++i]; while (i < e && c >= 48 && c <= 57) { m = m * 10 + c - 48; d--; any = true; c = B[++i]; } } if (!any) return 0; if ((c === 101 || c === 69) && i < e) { c = B[++i]; let es = 1, x = 0; if (c === 45) { es = -1; c = B[++i]; } else if (c === 43) c = B[++i]; while (i < e && c >= 48 && c <= 57) { x = x * 10 + c - 48; c = B[++i]; } d += es * x; } if (i < e && !(c === 32 || c === 9 || c === 44 || c === 59 || c === 13)) return 0; val[k++] = s0 * (d < 0 ? m / Math.pow(10, -d) : m * Math.pow(10, d)); } return k; };
  const keep = (B, i, e) => { const k = row(B, i, e); if (k < 3) return; if (n >= cap) { if (cap >= 6e6) return; cap = Math.min(6e6, cap * 2); const p2 = new Float64Array(cap * 3); p2.set(P); P = p2; if (C) { const c2 = new Float32Array(cap * 3); c2.set(C); C = c2; } } P[n * 3] = val[0]; P[n * 3 + 1] = val[1]; P[n * 3 + 2] = val[2]; if (C) { if (ci >= 0 && k >= ci + 3) for (let j = 0; j < 3; j++) { const c = C[n * 3 + j] = val[ci + j]; if (c > maxc) maxc = c; } else if (ii >= 0 && k > ii) { const c = C[n * 3] = val[ii]; if (c < lo) lo = c; if (c > hi) hi = c; } } n++; };
  const rd = file.stream().getReader(); let rest = new Uint8Array(0); for (;;) { const { done, value } = await rd.read(); let B = done ? rest : value; if (!done && rest.length) { B = new Uint8Array(rest.length + value.length); B.set(rest); B.set(value, rest.length); } let i = 0; for (;;) { const e = B.indexOf(10, i); if (e < 0) break; if (line++ % stride === 0) keep(B, i, e); i = e + 1; } if (done) { if (i < B.length) keep(B, i, B.length); break; } rest = B.slice(i); seen += value.length; if (performance.now() - tick > 200) { promptEl.textContent = `Reading ${name}: ${Math.round(seen / file.size * 100)}%`; await new Promise(r => setTimeout(r, 0)); tick = performance.now(); } }
  if (!n) throw new Error('no points were found'); const mn = [Infinity, Infinity, Infinity]; for (let i = 0; i < n * 3; i++) if (P[i] < mn[i % 3]) mn[i % 3] = P[i]; let far = ext === 'pts'; for (let k = 0; k < 3; k++) if (Math.abs(mn[k]) * u > 5000) far = true; if (!far) mn.fill(0);
  const pos = new Float32Array(n * 3); for (let i = 0; i < n * 3; i++) pos[i] = (P[i] - mn[i % 3]) * u; let col = null; if (C) { col = C.slice(0, n * 3); if (ci >= 0) { const q = maxc > 255 ? 1 / 65535 : maxc > 1 ? 1 / 255 : 1; for (let i = 0; i < col.length; i++) col[i] *= q; if (!(maxc > 0)) col = null; } else if (hi > lo) for (let i = 0; i < n; i++) col[i * 3] = col[i * 3 + 1] = col[i * 3 + 2] = (C[i * 3] - lo) / (hi - lo); else col = null; }
  log(`${name}: ${n.toLocaleString()} points loaded.` + (stride > 1 ? ` The scan is very dense, so every ${stride}th point was kept.` : '') + (far ? ` Moved so the lowest corner sits at 0,0,0 (it was at ${mn.map(x => x.toFixed(2)).join(', ')} in the scan's own units).` : '')); showPrompt(); return { objs: [makeCloud(pos, col, name)], scale: 1 };
}
function parsePLY(buf) { const u8 = new Uint8Array(buf); let end = -1; for (let i = 0; i < Math.min(u8.length, 8192); i++) if (u8[i] === 101 && String.fromCharCode(...u8.subarray(i, i + 10)) === 'end_header') { end = i + 10; while (u8[end] !== 10 && end < u8.length) end++; end++; break; } if (end < 0) throw new Error('not a PLY file');
  const head = new TextDecoder().decode(u8.subarray(0, end)).split(/\r?\n/), els = []; let fmtp = 'ascii'; head.forEach(l => { const p = l.trim().split(/\s+/); if (p[0] === 'format') fmtp = p[1]; else if (p[0] === 'element') els.push({ name: p[1], n: +p[2], props: [] }); else if (p[0] === 'property' && els.length) els[els.length - 1].props.push(p[1] === 'list' ? { list: true, ct: p[2], it: p[3], name: p[4] } : { type: p[1], name: p[2] }); });
  const vE = els.find(e => e.name === 'vertex'), fE = els.find(e => e.name === 'face'); if (!vE) throw new Error('the PLY file has no vertices'); const ix = n => vE.props.findIndex(p => p.name === n), X = ix('x'), Y = ix('y'), Z = ix('z'), R = ix('red'), G = ix('green'), B = ix('blue'); const pos = new Float32Array(vE.n * 3), col = R >= 0 ? new Float32Array(vE.n * 3) : null, faces = [];
  if (fmtp === 'ascii') { const lines = new TextDecoder().decode(u8.subarray(end)).split(/\r?\n/); let li = 0; for (const e of els) for (let k = 0; k < e.n; k++) { const p = (lines[li++] || '').trim().split(/\s+/).map(Number); if (e === vE) { pos[k * 3] = p[X]; pos[k * 3 + 1] = p[Y]; pos[k * 3 + 2] = p[Z]; if (col) { col[k * 3] = p[R] / 255; col[k * 3 + 1] = p[G] / 255; col[k * 3 + 2] = p[B] / 255; } } else if (e === fE) { for (let j = 2; j < p[0]; j++) faces.push(p[1], p[j], p[j + 1]); } } }
  else { const le = fmtp === 'binary_little_endian', dv = new DataView(buf), SZ = { char: 1, uchar: 1, int8: 1, uint8: 1, short: 2, ushort: 2, int16: 2, uint16: 2, int: 4, uint: 4, int32: 4, uint32: 4, float: 4, float32: 4, double: 8, float64: 8 }; let off = end;
    const rd = t => { let v; switch (t) { case 'char': case 'int8': v = dv.getInt8(off); break; case 'uchar': case 'uint8': v = dv.getUint8(off); break; case 'short': case 'int16': v = dv.getInt16(off, le); break; case 'ushort': case 'uint16': v = dv.getUint16(off, le); break; case 'int': case 'int32': v = dv.getInt32(off, le); break; case 'uint': case 'uint32': v = dv.getUint32(off, le); break; case 'float': case 'float32': v = dv.getFloat32(off, le); break; default: v = dv.getFloat64(off, le); } off += SZ[t] || 8; return v; };
    for (const e of els) for (let k = 0; k < e.n; k++) { const vals = []; for (const p of e.props) { if (p.list) { const c = rd(p.ct), a = []; for (let j = 0; j < c; j++) a.push(rd(p.it)); vals.push(a); } else vals.push(rd(p.type)); }
      if (e === vE) { pos[k * 3] = vals[X]; pos[k * 3 + 1] = vals[Y]; pos[k * 3 + 2] = vals[Z]; if (col) { col[k * 3] = vals[R] / 255; col[k * 3 + 1] = vals[G] / 255; col[k * 3 + 2] = vals[B] / 255; } } else if (e === fE) { const a = vals.find(Array.isArray) || []; for (let j = 1; j < a.length - 1; j++) faces.push(a[0], a[j], a[j + 1]); } } }
  if (faces.length) { const t = new Float32Array(faces.length * 3); faces.forEach((f, i) => { t[i * 3] = pos[f * 3]; t[i * 3 + 1] = pos[f * 3 + 1]; t[i * 3 + 2] = pos[f * 3 + 2]; }); return { mesh: t }; } return { pos, col }; }
def('PointCloud', async () => { const ids = await getObjects('Select points to turn into a point cloud, then Done', o => o.type === 'point' || o.type === 'cloud'); const pos = [];
  ids.forEach(id => { const o = byId(id); if (o.type === 'point') pos.push(...o.p); else pos.push(...meshWorld(o)); }); if (pos.length < 3) throw new Cancel(); ids.forEach(removeObj); setSel([addObj(makeCloud(pos)).id]); log(`Point cloud made from ${pos.length / 3} points.`); });
def('PointCloudContents', async () => { const ids = await getObjects('Select a point cloud', o => o.type === 'cloud'); ids.forEach(id => { const o = byId(id), b = tess(o).bb.getSize(V()); log(`${o.name || 'Point cloud'}: ${MESH.get(o.data).length / 3} points${o.cdata ? ' with colours' : ''}, ${fmt(b.x)} × ${fmt(b.y)} × ${fmt(b.z)}`); }); });
function orbit(v, a, b) { const O = st.opt; if (O.rotReverse) { a = -a; b = -b; }
  if (O.rotStyle === 'view') { if (!v.dirv) { v.dirv = V(Math.cos(v.ph) * Math.cos(v.th), Math.cos(v.ph) * Math.sin(v.th), Math.sin(v.ph)); const r = V(0, 0, 1).cross(v.dirv).normalize(); v.upv = v.dirv.clone().cross(r).normalize(); }
    v.dirv.applyAxisAngle(v.upv, -a); const right = v.upv.clone().cross(v.dirv).normalize(); v.dirv.applyAxisAngle(right, -b).normalize(); v.upv.applyAxisAngle(right, -b).normalize(); }
  else { if (v.dirv) { v.th = Math.atan2(v.dirv.y, v.dirv.x); v.ph = Math.asin(Math.max(-1, Math.min(1, v.dirv.z))); v.dirv = v.upv = null; } v.th -= a; v.ph = Math.max(-1.5, Math.min(1.5, v.ph + b)); }
  draw(); }
function arrowNav(key) { const s = (+st.opt.rotStep || 5) * Math.PI / 180, v = av; if (v.ortho) { const d = { ArrowLeft: [40, 0], ArrowRight: [-40, 0], ArrowUp: [0, 40], ArrowDown: [0, -40] }[key]; navigate(v, d[0], d[1], true); } else { const d = { ArrowLeft: [s, 0], ArrowRight: [-s, 0], ArrowUp: [0, s], ArrowDown: [0, -s] }[key]; orbit(v, d[0], d[1]); } }
const macroClean = m => String(m).replace(/^[!'\s]+/, '').trim();
function parseAliases(text) { const out = {}; text.split(/\r?\n/).forEach(l => { l = l.trim(); if (!l || /^[;#\[\/]/.test(l)) return; const m = l.match(/^([A-Za-z0-9_]+)\s*=\s*(.+)$/) || l.match(/^(\S+)\s+(.+)$/); if (m && m[1].length <= 24) out[m[1].toUpperCase()] = m[2].trim(); }); return out; }
$('#aliasfile').onchange = async e => { const f = e.target.files[0]; e.target.value = ''; if (!f || !optD) return; const got = parseAliases(await f.text()), keys = Object.keys(got); if (!keys.length) { $('#optmsg').textContent = `No aliases were found in ${f.name}.`; return; }
  Object.assign(optD.aliases, got); const bad = keys.filter(k => !resolveCmd(macroClean(got[k]).split(/\s+/)[0])); $('#optmsg').textContent = `Imported ${keys.length} aliases from ${f.name}.` + (bad.length ? ` ${bad.length} of them call commands this program does not have yet (${bad.slice(0, 6).join(', ')}${bad.length > 6 ? '…' : ''}). They are kept and will start working as those commands are added.` : ''); optDraw(); };
$('#optexport').onclick = () => saveFile('amario-cad-options.json', JSON.stringify(Object.assign({}, st.opt), null, 1), 'Options file');
$('#optimport').onclick = () => $('#optfile').click();
$('#optfile').onchange = async e => { const f = e.target.files[0]; e.target.value = ''; if (!f || !optD) return; try { const o = JSON.parse(await f.text()); Object.keys(OPT_DEF).forEach(k => { if (o[k] !== undefined) optD[k] = o[k]; }); $('#optmsg').textContent = `Loaded ${f.name}. Press OK to keep these settings.`; optDraw(); } catch (err) { $('#optmsg').textContent = `${f.name} is not an options file saved from this program.`; } };
Object.assign(window.CADAPI, {
  addCloud: (pts, cols) => { const f = [], c = []; Array.from(pts).forEach(p => f.push(...P3(p))); if (cols) Array.from(cols).forEach(q => { const a = Array.from(q); c.push((a[0] || 0) / 255, (a[1] || 0) / 255, (a[2] || 0) / 255); }); return addObj(makeCloud(f, c.length === f.length ? c : null)).id; },
  cloudPts: id => { const o = byId(id); if (!o || o.type !== 'cloud') return null; const P = meshWorld(o), out = []; for (let i = 0; i < P.length; i += 3) out.push([P[i], P[i + 1], P[i + 2]]); return out; }
});

/* ---------- face dimensions, gumball, control points, locking, viewport menu ---------- */
def('DimFace', async () => { let n = 0; for (;;) { const r = await ask({ kind: 'face', prompt: n ? 'Click another face, or Done' : 'Click a face of a solid to dimension it', enter: true }); if (!r.v) return; const ids = faceDimAt(r.v, r.x, r.y); if (ids) { n++; draw(); } } }, ['dimensionface', 'facedim']);
def('Lock', async () => { const ids = await getObjects('Select objects to lock'); ids.forEach(id => { byId(id).locked = true; }); setSel([]); dirty = true; repaintAll(); log(`Locked ${ids.length} object${ids.length > 1 ? 's' : ''}. Unlock releases them.`); });
def('Unlock', async () => { let n = 0; doc.objects.forEach(o => { if (o.locked) { delete o.locked; n++; } }); dirty = true; repaintAll(); log(n ? `Unlocked ${n} object${n > 1 ? 's' : ''}.` : 'Nothing was locked.'); });
// viewport views and per-viewport display
const mkCP = (x, y) => ({ x, y, n: x.clone().cross(y) });
const VIEWDEFS = { Top: { dir: V(0, 0, 1), up: V(0, 1, 0), cp: CP[0], grid: 0 }, Bottom: { dir: V(0, 0, -1), up: V(0, -1, 0), cp: mkCP(V(1, 0, 0), V(0, -1, 0)), grid: 0 }, Front: { dir: V(0, -1, 0), up: V(0, 0, 1), cp: CP[1], grid: 1 }, Back: { dir: V(0, 1, 0), up: V(0, 0, 1), cp: mkCP(V(-1, 0, 0), V(0, 0, 1)), grid: 1 },
  Right: { dir: V(1, 0, 0), up: V(0, 0, 1), cp: CP[2], grid: 2 }, Left: { dir: V(-1, 0, 0), up: V(0, 0, 1), cp: mkCP(V(0, -1, 0), V(0, 0, 1)), grid: 2 } };
function setView(v, name) { if (name === 'Perspective') { v.ortho = false; v.cam = v.camP; if (v.parAuto) v.par = v.parAuto = false; if (!v.cpKeep) { v.cp = CP[0]; v.grid = 0; } } else { const d = VIEWDEFS[name]; if (!d) return; Object.assign(v, d); v.cpKeep = false; v.ortho = true; v.cam = v.camO; } v.name = name; v.el.querySelector('.vt').textContent = name + ' ▾'; draw(); if (uiReady) { syncViewTabs(); if (!sel.size) refreshProps(); } }
['Top', 'Bottom', 'Front', 'Back', 'Right', 'Left', 'Perspective'].forEach(n => def(n, async () => goView(av, n)));
// what every view button, tab, menu and shortcut uses: change the view, then fit the whole drawing in it
function goView(v, name) { setView(v, name); zoomExtents(null, null, v); }
['Shaded', 'Wireframe', 'Ghosted'].forEach(n => def(n, async () => { av.display = n.toLowerCase(); $('#dispsel').value = av.display; draw(); }));
const vmenu = $('#vmenu');
function viewMenu(v, anchor) { vmenu.textContent = ''; const add = (t, fn, on) => { const b = document.createElement('button'); b.type = 'button'; b.textContent = (on ? '● ' : '') + t; b.onclick = () => { vmenu.hidden = true; fn(); }; vmenu.appendChild(b); }, sep = t => { const s = document.createElement('div'); s.textContent = t; vmenu.appendChild(s); };
  add(isMax() ? 'Restore four viewports' : 'Maximize', () => maximize(v, !isMax())); if (isMax()) add('Next viewport', () => { const q = views[(views.indexOf(v) + 1) % views.length]; maximize(q, true); requestAnimationFrame(() => { const r = q.el.getBoundingClientRect(); q.w = r.width; q.h = r.height; zoomExtents(null, null, q); }); }); add('Zoom extents', () => zoomExtents()); if (!v.ortho) add(v.par ? 'Perspective projection' : 'Parallel projection', () => { v.par = !v.par; draw(); });
  sep('Display'); ['Wireframe', 'Shaded', 'Rendered', 'Ghosted', 'XRay', 'Technical'].forEach(m => add(m, () => { v.display = m.toLowerCase(); if (v === av) $('#dispsel').value = v.display; draw(); }, v.display === m.toLowerCase()));
  sep('Set view'); ['Top', 'Bottom', 'Front', 'Back', 'Right', 'Left', 'Perspective'].forEach(m => add(m, () => goView(v, m), v.name === m));
  const r = anchor.getBoundingClientRect(); vmenu.hidden = false; vmenu.style.left = Math.max(4, Math.min(innerWidth - vmenu.offsetWidth - 4, r.left)) + 'px'; vmenu.style.top = Math.min(innerHeight - vmenu.offsetHeight - 4, r.bottom + 2) + 'px'; }
addEventListener('pointerdown', e => { if (!vmenu.hidden && !e.target.closest('#vmenu') && !e.target.closest('.vt') && !e.target.closest('#menubar')) vmenu.hidden = true; }, true);
// gumball and control points, drawn over the viewports
st.gumball = true; st.grips = new Set(); let gdrag = null, pendingGum = null;
const gumEl = $('#gum'); let AXES = [['X', V(1, 0, 0), '#d6362b'], ['Y', V(0, 1, 0), '#2e9e4f'], ['Z', V(0, 0, 1), '#2f6fde']];
function gripList(o) { if (o.type === 'dim' && o.pts) return o.pts.map((p, i) => ({ get: () => o.pts[i], set: q => { o.pts[i] = q; if (i === 0) o.a = o.b = o.off = q; } })); if (o.type === 'dim' && o.c) return ['c', 'a', 'b', 'off'].map(k => ({ get: () => o[k], set: q => { o[k] = q; } })); if (o.type === 'arc') return arcGrips(o); if (isSolid(o)) return solidGrips(o); if (o.type === 'polyline' || o.type === 'spline') return o.pts.map((p, i) => ({ get: () => o.pts[i], set: q => { o.pts[i] = q; } })); if (o.type === 'point' || o.type === 'text') return [{ get: () => o.p, set: q => { o.p = q; } }]; if (o.type === 'circle') return [{ get: () => o.c, set: q => { o.c = q; } }, { get: () => A(T(o.c).add(T(o.u))), set: q => { const r0 = T(o.u).length(), r1 = T(q).distanceTo(T(o.c)); if (r1 > 1e-6) { o.u = A(T(o.u).multiplyScalar(r1 / r0)); o.v = A(T(o.v).multiplyScalar(r1 / r0)); } } }]; if (o.type === 'dim') return ['a', 'b', 'off'].map(k => ({ get: () => o[k], set: q => { o[k] = q; } })); return []; }
function drawOverlay() {
  const R = viewsEl.getBoundingClientRect(); let s = ''; const idle = !req && !running, big = isPhone();
  const gum = st.gumball && idle && sel.size > 0 && sel.size <= 600 && !(gdrag && gdrag.kind === 'grip'); let c = null; if (gum) { AXES = gumAxes().map((a, i) => [a[0], a[1], colr(['gmX', 'gmY', 'gmZ'][i])]); c = gumCenter(); }
  views.forEach((v, vi) => { const r = v.el.getBoundingClientRect(); if (r.width < 2 || r.height < 2) return; const ox = r.left - R.left, oy = r.top - R.top, inb = p => p.z <= 1 && p.x >= 0 && p.y >= 0 && p.x <= v.w && p.y <= v.h;
    st.grips.forEach(id => { const o = byId(id); if (!o || !shown(o)) return; gripList(o).forEach((g, gi) => { const p = toScreen(T(g.get()), v); if (inb(p)) s += `<rect class="gh grip" data-grip="${id}:${gi}" data-v="${vi}" x="${ox + p.x - (big ? 9 : 5)}" y="${oy + p.y - (big ? 9 : 5)}" width="${big ? 18 : 10}" height="${big ? 18 : 10}"/>`; }); });
    if (req && req.smartPts) req.smartPts.forEach(S => { const p = toScreen(S, v); if (inb(p)) s += `<path d="M${ox + p.x - 6} ${oy + p.y}H${ox + p.x + 6}M${ox + p.x} ${oy + p.y - 6}V${oy + p.y + 6}" stroke="#ffb000" stroke-width="2"/>`; });
    if (st.face && idle) { const F = st.face, p0 = toScreen(F.center, v), p1 = toScreen(F.center.clone().add(F.n), v), dx = p1.x - p0.x, dy = p1.y - p0.y, len = Math.hypot(dx, dy); if (inb(p0) && len > 0.02) { const L = big ? 104 : 66, ex = ox + p0.x + dx / len * L, ey = oy + p0.y + dy / len * L; s += `<line x1="${ox + p0.x}" y1="${oy + p0.y}" x2="${ex}" y2="${ey}" stroke="#e07a00" stroke-width="3"/><circle class="gh" data-f="1" data-v="${vi}" cx="${ex}" cy="${ey}" r="${big ? 14 : 9}" fill="#e07a00"/>`; } }
    if (c) { const p0 = toScreen(c, v); if (!inb(p0)) return; AXES.forEach(([nm, ax, col]) => { const p1 = toScreen(c.clone().add(ax), v), dx = p1.x - p0.x, dy = p1.y - p0.y, len = Math.hypot(dx, dy); if (len < 0.02) return; const L = big ? 104 : 66, ex = ox + p0.x + dx / len * L, ey = oy + p0.y + dy / len * L;
      const q = big ? 9 : 6, mx = ox + p0.x + dx / len * L * 0.56, my = oy + p0.y + dy / len * L * 0.56;
      s += `<line x1="${ox + p0.x}" y1="${oy + p0.y}" x2="${ex}" y2="${ey}" stroke="${col}" stroke-width="2.5"/><circle class="gh" data-g="${nm}" data-v="${vi}" cx="${ex}" cy="${ey}" r="${big ? 13 : 8}" fill="${col}"/><rect class="gh" data-s="${nm}" data-v="${vi}" data-l="${(L * 0.56 / len).toFixed(5)}" x="${mx - q}" y="${my - q}" width="${q * 2}" height="${q * 2}" fill="${col}"/>`; }); const vd = v.ortho ? v.dir : v.cam.position.clone().sub(c).normalize(), pr = toScreen(c.clone().add(V().setFromMatrixColumn(v.cam.matrixWorld, 0)), v), ppu = Math.hypot(pr.x - p0.x, pr.y - p0.y) || 1, Rw = (big ? 62 : 46) / ppu;
      AXES.forEach(([nm, ax, col], i) => { if (Math.abs(ax.dot(vd)) < 0.2) return; const e1 = AXES[(i + 1) % 3][1], e2 = AXES[(i + 2) % 3][1]; let dp = ''; for (let k = 0; k <= 10; k++) { const a = k * Math.PI / 20, q = toScreen(c.clone().addScaledVector(e1, Math.cos(a) * Rw).addScaledVector(e2, Math.sin(a) * Rw), v); dp += (k ? 'L' : 'M') + (ox + q.x).toFixed(1) + ' ' + (oy + q.y).toFixed(1); }
        s += `<path d="${dp}" fill="none" stroke="${col}" stroke-width="3.5" stroke-linecap="round"/><path class="gr" data-r="${nm}" data-v="${vi}" d="${dp}" stroke="transparent" stroke-width="${big ? 26 : 16}"/>`; });
      s += `<circle cx="${ox + p0.x}" cy="${oy + p0.y}" r="4" fill="#fff" stroke="#333"/>`; } });
  gumEl.innerHTML = s; drawCubes(); drawAxes(); drawUcs(); syncViewProps();
}
gumEl.addEventListener('pointerdown', e => { const t = e.target.closest('.gh,.gr'); if (!t) return; e.preventDefault(); e.stopPropagation(); const v = views[+t.dataset.v]; setActive(v);
  if (t.dataset.f) { const F = st.face; if (!F) return; const p0 = toScreen(F.center, v), p1 = toScreen(F.center.clone().add(F.n), v), ppu = Math.hypot(p1.x - p0.x, p1.y - p0.y); gdrag = { kind: 'face', nm: 'the face', ax: F.n.clone(), F, x0: e.clientX, y0: e.clientY, sx: (p1.x - p0.x) / ppu, sy: (p1.y - p0.y) / ppu, ppu, L: F.edges.map(([p, q]) => ({ pts: [p, q] })), t: 0, moved: false }; }
  else if (t.dataset.s) { const [nm, ax] = AXES.find(a => a[0] === t.dataset.s), c = gumCenter(), p0 = toScreen(c, v), p1 = toScreen(c.clone().add(ax), v), ppu = Math.hypot(p1.x - p0.x, p1.y - p0.y); gdrag = { kind: 'scl', nm, ax, c, hw: +t.dataset.l, x0: e.clientX, y0: e.clientY, sx: (p1.x - p0.x) / ppu, sy: (p1.y - p0.y) / ppu, ppu, ids: [...sel], L: selLines([...sel]), f: 1, moved: false }; }
  else if (t.dataset.r) { const i = AXES.findIndex(a => a[0] === t.dataset.r), d = { kind: 'rot', nm: AXES[i][0], ax: AXES[i][1], e1: AXES[(i + 1) % 3][1], e2: AXES[(i + 2) % 3][1], c: gumCenter(), v, x0: e.clientX, y0: e.clientY, ids: [...sel], L: selLines([...sel]), deg: 0, moved: false }; d.a0 = rotAng(d, e); gdrag = d; }
  else if (t.dataset.g) { const [nm, ax] = AXES.find(a => a[0] === t.dataset.g), c = gumCenter(), p0 = toScreen(c, v), p1 = toScreen(c.clone().add(ax), v), ppu = Math.hypot(p1.x - p0.x, p1.y - p0.y); gdrag = { kind: 'gum', nm, ax, x0: e.clientX, y0: e.clientY, sx: (p1.x - p0.x) / ppu, sy: (p1.y - p0.y) / ppu, ppu, ids: [...sel], L: selLines([...sel]), t: 0, moved: false }; }
  else { const [id, gi] = t.dataset.grip.split(':'), o = byId(id); if (!o) return; gdrag = { kind: 'grip', o, g: gripList(o)[+gi], v, p0: T(gripList(o)[+gi].get()), moved: false }; } });
addEventListener('pointermove', e => { const d = gdrag; if (!d) return;
  if (d.kind === 'face') { let t = ((e.clientX - d.x0) * d.sx + (e.clientY - d.y0) * d.sy) / d.ppu; if (Math.abs(t) * d.ppu > 4) d.moved = true; if (!d.moved) return; if (st.gridSnap) t = Math.round(t / st.snapStep) * st.snapStep; d.t = t; setPreview(moved(d.L, new THREE.Matrix4().makeTranslation(d.ax.x * t, d.ax.y * t, d.ax.z * t))); $('#coords').textContent = `face ${t >= 0 ? 'pulled' : 'pushed'} ${fmt(Math.abs(t))}`; return; }
  if (d.kind === 'scl') { const t = ((e.clientX - d.x0) * d.sx + (e.clientY - d.y0) * d.sy) / d.ppu; if (Math.abs(t) * d.ppu > 4) d.moved = true; if (!d.moved) return; let f = Math.max(0.01, (d.hw + t) / d.hw); f = st.gridSnap ? Math.max(0.05, Math.round(f * 20) / 20) : Math.round(f * 1000) / 1000; d.f = f; d.uni = e.shiftKey; setPreview(moved(d.L, sclM(d.c, d.ax, f, d.uni))); $('#coords').textContent = `scaled ${f} ${d.uni ? 'in all directions' : 'along ' + d.nm}`; return; }
  if (d.kind === 'rot') { if (Math.hypot(e.clientX - d.x0, e.clientY - d.y0) > 4) d.moved = true; const a = rotAng(d, e); if (!d.moved || a == null || d.a0 == null) return; let g = (a - d.a0) * 180 / Math.PI; while (g > 180) g -= 360; while (g <= -180) g += 360; g = st.gridSnap ? Math.round(g / 5) * 5 : Math.round(g * 10) / 10; d.deg = g; setPreview(moved(d.L, rotM(d.c, d.ax, g))); $('#coords').textContent = `rotated ${g}° about ${d.nm}`; return; }
  if (d.kind === 'gum') { let t = ((e.clientX - d.x0) * d.sx + (e.clientY - d.y0) * d.sy) / d.ppu; if (Math.abs(t) * d.ppu > 4) d.moved = true; if (!d.moved) return; if (st.gridSnap) t = Math.round(t / st.snapStep) * st.snapStep; d.t = t; setPreview(moved(d.L, new THREE.Matrix4().makeTranslation(d.ax.x * t, d.ax.y * t, d.ax.z * t))); $('#coords').textContent = `moved ${fmt(t)} along ${d.nm}`; }
  else { const r = d.v.el.getBoundingClientRect(), q = planeHit(d.v, e.clientX - r.left, e.clientY - r.top, d.p0); if (!q) return; d.moved = true; const cp = d.v.cp, k = st.snapStep; let p = q; const sn = st.osnap ? findSnap(d.v, e.clientX - r.left, e.clientY - r.top, d.o.id) : null; if (sn) p = sn.p; else if (st.gridSnap) p = cp.x.clone().multiplyScalar(Math.round(q.dot(cp.x) / k) * k).addScaledVector(cp.y, Math.round(q.dot(cp.y) / k) * k).addScaledVector(cp.n, q.dot(cp.n)); d.g.set(A(p)); touch(d.o); draw(); $('#coords').textContent = `x ${fmt(p.x)}  y ${fmt(p.y)}  z ${fmt(p.z)}`; } });
addEventListener('pointerup', () => { const d = gdrag; if (!d) return; gdrag = null;
  if (d.kind === 'face') { setPreview([]); if (d.moved) { if (Math.abs(d.t) > 1e-9) pushPull(d.F, d.t); } else gumInput(d); draw(); return; }
  if (d.kind === 'scl') { setPreview([]); if (d.moved) { if (Math.abs(d.f - 1) > 1e-9) { xformIds(d.ids, sclM(d.c, d.ax, d.f, d.uni)); commit(); } } else gumInput(d); draw(); return; }
  if (d.kind === 'rot') { setPreview([]); if (d.moved) { if (Math.abs(d.deg) > 1e-9) { xformIds(d.ids, rotM(d.c, d.ax, d.deg)); commit(); } } else gumInput(d); draw(); return; }
  if (d.kind === 'gum') { setPreview([]); if (d.moved) { if (Math.abs(d.t) > 1e-9) { xformIds(d.ids, new THREE.Matrix4().makeTranslation(d.ax.x * d.t, d.ax.y * d.t, d.ax.z * d.t)); commit(); } } else gumInput(d); }
  else if (d.moved) commit(); draw(); });
def('GumballMove', async () => { const d = pendingGum; pendingGum = null; if (!d) return; const t = await getNumber(`Distance to move along ${d.nm}`, st.lastGum || 1); if (!t) throw new Cancel(); st.lastGum = t; xformIds(d.ids.filter(byId), new THREE.Matrix4().makeTranslation(d.ax.x * t, d.ax.y * t, d.ax.z * t)); }); CMD.gumballmove.quiet = true;
// clicking a gumball handle opens a small box right there for typing the distance or angle
const sclM = (c, a, f, uni) => { const S = new THREE.Matrix4(), k = f - 1; if (uni) S.makeScale(f, f, f); else S.set(1 + k * a.x * a.x, k * a.x * a.y, k * a.x * a.z, 0, k * a.y * a.x, 1 + k * a.y * a.y, k * a.y * a.z, 0, k * a.z * a.x, k * a.z * a.y, 1 + k * a.z * a.z, 0, 0, 0, 0, 1); return new THREE.Matrix4().makeTranslation(c.x, c.y, c.z).multiply(S).multiply(new THREE.Matrix4().makeTranslation(-c.x, -c.y, -c.z)); };
const gi = $('#guminput'); let giD = null;
function gumInput(d) { giD = d; const R = viewsEl.getBoundingClientRect(); gi.value = ''; gi.placeholder = d.kind === 'face' ? 'distance to pull (negative pushes)' : d.kind === 'rot' ? `angle about ${d.nm}` : d.kind === 'scl' ? `scale along ${d.nm}` : `distance along ${d.nm}`; gi.style.left = Math.max(4, Math.min(R.width - 150, d.x0 - R.left + 12)) + 'px'; gi.style.top = Math.max(4, Math.min(R.height - 40, d.y0 - R.top - 15)) + 'px'; gi.hidden = false; setTimeout(() => gi.focus(), 0); }
function gumApply() { const d = giD, txt = gi.value; giD = null; gi.hidden = true; if (!d || !txt.trim()) return; if (d.kind === 'face') { const t = parseLen(txt); if (!t) return log('Type a distance, for example 2, -3/4 or 18mm.', true); pushPull(d.F, t); return; } const ids = d.ids.filter(byId);
  if (d.kind === 'scl') { const f = parseFloat(txt); if (!(f > 0)) return log('Type a scale factor, for example 2 or 0.5.', true); xformIds(ids, sclM(d.c, d.ax, f, false)); log(`Scaled ${f} along ${d.nm}.`); }
  else if (d.kind === 'rot') { const a = parseFloat(txt); if (!a) return log('Type an angle in degrees.', true); xformIds(ids, rotM(d.c, d.ax, a)); log(`Rotated ${a}° about ${d.nm}.`); }
  else { const t = parseLen(txt); if (!t) return log('Type a distance, for example 12, 3/4 or 18mm.', true); xformIds(ids, new THREE.Matrix4().makeTranslation(d.ax.x * t, d.ax.y * t, d.ax.z * t)); log(`Moved ${fmt(t)} along ${d.nm}.`); }
  commit(); draw(); }
gi.addEventListener('keydown', e => { e.stopPropagation(); if (e.key === 'Enter') { e.preventDefault(); gumApply(); } else if (e.key === 'Escape') { giD = null; gi.hidden = true; } });
gi.addEventListener('blur', () => { giD = null; gi.hidden = true; });
gi.addEventListener('pointerdown', e => e.stopPropagation());
function rotAng(d, e) { const r = d.v.el.getBoundingClientRect(), hp = ray(d.v, e.clientX - r.left, e.clientY - r.top).intersectPlane(new THREE.Plane().setFromNormalAndCoplanarPoint(d.ax, d.c), V()); if (!hp) return null; const q = hp.sub(d.c); return Math.atan2(q.dot(d.e2), q.dot(d.e1)); }
def('GumballRotate', async () => { const d = pendingGum; pendingGum = null; if (!d) return; const a = await getNumber(`Angle to rotate about ${d.nm}`, 90, { angle: true }); if (!a) throw new Cancel(); xformIds(d.ids.filter(byId), rotM(d.c, d.ax, a)); log(`Rotated ${a}° about ${d.nm}.`); }); CMD.gumballrotate.quiet = true;
def('Gumball', async () => { st.gumball = !st.gumball; syncStatus(); draw(); log(`Gumball ${st.gumball ? 'on' : 'off'}.`); });
def('PointsOn', async () => { const ids = await getObjects('Select curves, points, text or dimensions to edit their points', o => gripList(o).length > 0); let n = 0; ids.forEach(id => { if (n < 600) { st.grips.add(id); n += gripList(byId(id)).length; } }); setSel([]); draw(); log('Drag a point to move it. PointsOff or Esc hides the points.'); }, ['pon']);
def('PointsOff', async () => { st.grips.clear(); draw(); }, ['poff']);

/* ---------- batch: layer locks, filter, history, named views, popup, more display modes ---------- */
const isLocked = o => !!(o && (o.locked || layLock(layerOf(o))));
st.filter = { Curves: true, Solids: true, Points: true, Annotations: true, Meshes: true }; st.planar = true;
function passFilter(o) { const f = st.filter; if (isCurve(o)) return f.Curves; if (o.type === 'extrusion' || (o.type === 'mesh' && o.part)) return f.Solids; if (o.type === 'point' || o.type === 'cloud') return f.Points; if (o.type === 'dim' || o.type === 'text') return f.Annotations; return f.Meshes; }
function popup(anchor, build, above) { const draw2 = () => { vmenu.textContent = ''; build((t, fn, on, keep) => { const b = document.createElement('button'); b.type = 'button'; b.textContent = (on ? '● ' : on === false ? '○ ' : '') + t; b.onclick = () => { if (keep) { fn(); draw2(); } else { vmenu.hidden = true; fn(); } }; vmenu.appendChild(b); }, t => { const s = document.createElement('div'); s.textContent = t; vmenu.appendChild(s); }); };
  draw2(); vmenu.hidden = false; const r = anchor.getBoundingClientRect ? anchor.getBoundingClientRect() : { left: anchor.x, right: anchor.x, top: anchor.y, bottom: anchor.y }; vmenu.style.left = Math.max(4, Math.min(innerWidth - vmenu.offsetWidth - 4, r.left)) + 'px'; vmenu.style.top = Math.max(4, above ? r.top - vmenu.offsetHeight - 4 : Math.min(innerHeight - vmenu.offsetHeight - 4, r.bottom + 2)) + 'px'; }
function filterMenu() { popup($('#b-filter'), (add, sep) => { sep('Selection filter'); Object.keys(st.filter).forEach(k => add(k, () => { st.filter[k] = !st.filter[k]; syncStatus(); }, !!st.filter[k], true)); add('Allow everything', () => { Object.keys(st.filter).forEach(k => st.filter[k] = true); syncStatus(); }); }, true); }
def('SelectionFilter', async () => filterMenu(), ['filter']); CMD.selectionfilter.quiet = true;
def('Planar', async () => { st.planar = !st.planar; syncStatus(); log(`Planar ${st.planar ? 'on: new points stay level with the last point' : 'off: new points land on the construction plane'}.`); });
const histAll = [];
def('CommandHistory', async () => { $('#histtext').value = histAll.join('\n'); $('#histdlg').showModal(); const t = $('#histtext'); t.scrollTop = t.scrollHeight; }); CMD.commandhistory.quiet = true;
$('#histclose').onclick = () => $('#histdlg').close(); $('#histcopy').onclick = async () => { try { await navigator.clipboard.writeText($('#histtext').value); $('#histcopy').textContent = 'Copied'; } catch (e) { $('#histtext').select(); } setTimeout(() => $('#histcopy').textContent = 'Copy all', 1500); };
def('NamedView', async () => { doc.namedViews = doc.namedViews || {}; const names = Object.keys(doc.namedViews), r = await ask({ kind: 'option', prompt: names.length ? `Named views: ${names.join(', ')}` : 'No named views saved yet', options: names.length ? ['Save', 'Restore', 'Delete'] : ['Save'] }), v = av;
  if (r.opt === 'Save') { const s = await ask({ kind: 'string', prompt: 'Name for this view' }); if (!s.str) throw new Cancel(); doc.namedViews[s.str] = { view: v.name, target: A(v.target), size: v.size, th: v.th, ph: v.ph, dist: v.dist, dirv: v.dirv ? A(v.dirv) : null, upv: v.upv ? A(v.upv) : null }; dirty = true; log(`Saved view "${s.str}".`); }
  else { const p = await ask({ kind: 'option', prompt: r.opt === 'Delete' ? 'View to delete' : 'View to restore', options: names }), n = doc.namedViews[p.opt]; if (!n) throw new Cancel(); if (r.opt === 'Delete') { delete doc.namedViews[p.opt]; dirty = true; return log(`Deleted view "${p.opt}".`); }
    setView(v, n.view); v.target.fromArray(n.target); v.size = n.size; v.th = n.th; v.ph = n.ph; v.dist = n.dist; v.dirv = n.dirv ? T(n.dirv) : null; v.upv = n.upv ? T(n.upv) : null; draw(); log(`Restored view "${p.opt}" in the ${v.name} viewport.`); } }, ['namedviews']);
function midPopup(v, x, y) { const R = v.el.getBoundingClientRect(), seen = new Set(), recent = []; for (let i = cmdHist.length - 1; i >= 0 && recent.length < 6; i--) { const k = resolveCmd(cmdHist[i].split(/\s+/)[0]); if (k && !seen.has(k) && !CMD[k].quiet) { seen.add(k); recent.push(CMD[k].name); } }
  popup({ x: R.left + x, y: R.top + y }, (add, sep) => { if (recent.length) { sep('Recent commands'); recent.forEach(n => add(n, () => run(n))); } sep('Common'); ['ZoomExtents', 'ZoomSelected', 'Undo', 'SelAll', 'Hide', 'Show', 'Options'].forEach(n => add(n, () => run(n))); }); }
['Rendered', 'Technical', 'XRay'].forEach(n => def(n, async () => { av.display = n.toLowerCase(); $('#dispsel').value = av.display; draw(); }));

/* ---------- face selection with push and pull, SmartTrack ---------- */
function faceFromPlane(id, n, point) {
  const z = vis.get(id); if (!z || !z.mesh) return null; const P = z.mesh.geometry.attributes.position.array, d0 = n.dot(point), a = V(), b = V(), c = V(), key = p => Math.round(p.x * 1e3) + ',' + Math.round(p.y * 1e3) + ',' + Math.round(p.z * 1e3), em = new Map(), pts = [];
  for (let i = 0; i < P.length; i += 9) { a.fromArray(P, i); b.fromArray(P, i + 3); c.fromArray(P, i + 6); if (Math.abs(n.dot(a) - d0) > 2e-3 || Math.abs(n.dot(b) - d0) > 2e-3 || Math.abs(n.dot(c) - d0) > 2e-3) continue; const t = [a.clone(), b.clone(), c.clone()]; pts.push(...t);
    for (let k = 0; k < 3; k++) { const p = t[k], q = t[(k + 1) % 3], kp = key(p), kq = key(q), ek = kp < kq ? kp + '|' + kq : kq + '|' + kp, e = em.get(ek) || { p, q, n: 0 }; e.n++; em.set(ek, e); } }
  if (pts.length < 3) return null; const edges = []; let u = null, best = 0; em.forEach(e => { if (e.n === 1) { edges.push([e.p, e.q]); const l = e.p.distanceTo(e.q); if (l > best) { best = l; u = e.q.clone().sub(e.p); } } }); if (!u) u = perp(n); u.addScaledVector(n, -u.dot(n)).normalize();
  const up = Math.abs(n.z) > 0.9 ? V(0, 1, 0) : V(0, 0, 1); let w = n.clone().cross(u); if (Math.abs(u.dot(up)) > Math.abs(w.dot(up))) { u = w; w = n.clone().cross(u); } if (w.dot(up) < 0) { u.negate(); w = n.clone().cross(u); }
  let u0 = 1e9, u1 = -1e9, w0 = 1e9, w1 = -1e9; pts.forEach(p => { const s = p.dot(u), t = p.dot(w); u0 = Math.min(u0, s); u1 = Math.max(u1, s); w0 = Math.min(w0, t); w1 = Math.max(w1, t); });
  const on = (s, t, lift) => point.clone().addScaledVector(n, lift || 0).addScaledVector(u, s - point.dot(u)).addScaledVector(w, t - point.dot(w));
  return { id, n: n.clone(), point: point.clone(), u, w, u0, u1, w0, w1, edges, on, center: on((u0 + u1) / 2, (w0 + w1) / 2) };
}
function faceAt(v, x, y) { ray(v, x, y); const ms = []; vis.forEach(z => { const o = byId(z.g.userData.id); if (z.mesh && z.g.visible && o && !isLocked(o)) ms.push(z.mesh); }); const hit = rc.intersectObjects(ms, false)[0]; if (!hit || !hit.face) { log('No face there. Click on a face of a solid.'); return null; }
  const n = hit.face.normal.clone().normalize(); if (n.dot(rc.ray.direction) > 0) n.negate(); return faceFromPlane(hit.object.userData.id, n, hit.point); }
function faceDims(F) { const gap = doc.dimH * 1.6, out = [], C = (s, t) => F.on(s, t, 0.02); ensureLayer('Dimensions', '#8a2be2');
  if (F.u1 - F.u0 > 1e-6) out.push(addObj({ type: 'dim', a: A(C(F.u0, F.w0)), b: A(C(F.u1, F.w0)), off: A(C(F.u0, F.w0 - gap)), d: A(F.u), n: A(F.n), layer: 'Dimensions' }).id);
  if (F.w1 - F.w0 > 1e-6) out.push(addObj({ type: 'dim', a: A(C(F.u0, F.w0)), b: A(C(F.u0, F.w1)), off: A(C(F.u0 - gap, F.w0)), d: A(F.w), n: A(F.n), layer: 'Dimensions' }).id);
  log(`Face is ${fmt(F.u1 - F.u0)} × ${fmt(F.w1 - F.w0)}.`); return out; }
function faceDimAt(v, x, y) { const F = faceAt(v, x, y); return F ? faceDims(F) : null; }
const faceGeo = new THREE.BufferGeometry(), faceHL = new THREE.LineSegments(faceGeo, new THREE.LineBasicMaterial({ color: 0xffb000, depthTest: false })); faceHL.renderOrder = 11; faceHL.frustumCulled = false; scene.add(faceHL);
function showFace(F) { const pos = []; if (F) F.edges.forEach(([p, q]) => pos.push(p.x, p.y, p.z, q.x, q.y, q.z)); faceGeo.setAttribute('position', new THREE.Float32BufferAttribute(pos, 3)); }
function clearFace() { st.face = null; showFace(null); if (uiReady) syncSelbar(); draw(); }
function selectFace(F) { if (!F) return; setSel([]); st.face = F; showFace(F); syncSelbar(); draw(); }
function pushPull(F, t) { const o = byId(F.id), n = F.n; if (!o || !t) return false;
  if (o.type === 'extrusion') { const d = T(o.dir), dh = d.clone().normalize(), al = n.dot(dh), p = o.pts.map(T);
    if (Math.abs(al) > 0.999) { const top = F.center.clone().sub(p[0]).dot(dh) > d.length() / 2; if (d.length() + t < 1e-3) return log('That would push the face through the other side.', true), false; if (top) o.dir = A(d.addScaledVector(n, t)); else { o.pts = p.map(q => A(q.addScaledVector(n, t))); o.dir = A(d.addScaledVector(n, -t)); } }
    else { if (o.smooth) return log('The curved side of a cylinder cannot be pushed or pulled.', true), false; let done = false; for (let i = 0; i < p.length && !done; i++) { const a = p[i], b = p[(i + 1) % p.length], en = b.clone().sub(a).cross(d).normalize(); if (Math.abs(en.dot(n)) > 0.999 && Math.abs(F.center.clone().sub(a).dot(n)) < 2e-3) { o.pts[i] = A(a.clone().addScaledVector(n, t)); o.pts[(i + 1) % p.length] = A(b.clone().addScaledVector(n, t)); done = true; } } if (!done) return log('That face could not be moved.', true), false; } }
  else { const P = new Float32Array(meshWorld(o)), d0 = n.dot(F.point); for (let i = 0; i < P.length; i += 3) { if (Math.abs(n.x * P[i] + n.y * P[i + 1] + n.z * P[i + 2] - d0) < 2e-3) { P[i] += n.x * t; P[i + 1] += n.y * t; P[i + 2] += n.z * t; } } o.data = putMesh(P); delete o.m; }
  touch(o); commit(); const nf = faceFromPlane(F.id, n, F.point.clone().addScaledVector(n, t)); if (nf) { st.face = nf; showFace(nf); } else clearFace(); log(`Face ${t > 0 ? 'pulled' : 'pushed'} ${fmt(Math.abs(t))}.`); syncSelbar(); draw(); return true; }
def('SelFace', async () => { const r = await ask({ kind: 'face', prompt: 'Click a face of a solid to select it', enter: true }); if (!r.v) return; const F = faceAt(r.v, r.x, r.y); if (F) setTimeout(() => selectFace(F), 0); }, ['selectface', 'pushpull']); CMD.selface.quiet = true;
$('#facedim').onclick = () => { const F = st.face; if (!F) return; const ids = faceDims(F); commit(); selectFace(F); draw(); };
$('#facenone').onclick = () => clearFace(); $('#facebar').addEventListener('pointerdown', e => e.stopPropagation());
// SmartTrack: rest the cursor on a snap point to mark it, then guide lines run from it along the construction plane axes
st.smart = true; let smartKey = null, smartT = 0;
function smartHover(p) { const k = p ? [p.x, p.y, p.z].map(x => Math.round(x * 1e4)).join(',') : null; if (k === smartKey) return; smartKey = k; clearTimeout(smartT); if (!p || !req || !st.smart) return; const rq = req, q = p.clone();
  smartT = setTimeout(() => { if (req !== rq || smartKey !== k) return; rq.smartPts = rq.smartPts || []; const i = rq.smartPts.findIndex(s => s.distanceTo(q) < 1e-6); if (i >= 0) rq.smartPts.splice(i, 1); else { rq.smartPts.push(q); if (rq.smartPts.length > 5) rq.smartPts.shift(); } draw(); }, 420); }
function smartTrack(v, raw, r, track) { const cp = v.cp, s0 = toScreen(raw, v), s1 = toScreen(raw.clone().add(cp.x), v), ppu = Math.hypot(s1.x - s0.x, s1.y - s0.y) || 1, tol = 9 / ppu, cands = [];
  r.smartPts.forEach(S => [[cp.x, cp.y], [cp.y, cp.x]].forEach(([ax, pa]) => { const dist = Math.abs(raw.clone().sub(S).dot(pa)); if (dist < tol && raw.distanceTo(S) > tol) cands.push({ S, ax, pa, dist }); })); if (!cands.length) return null; cands.sort((a, b) => a.dist - b.dist);
  const A_ = cands[0], B_ = cands.find(c => c.ax !== A_.ax); let along = raw.clone().sub(A_.S).dot(A_.ax), q, lines;
  if (B_) { q = A_.S.clone().addScaledVector(A_.ax, B_.S.clone().sub(A_.S).dot(A_.ax)); lines = [[A_.S, q], [B_.S, q]]; }
  else { q = null; if (track && track.dir && r.base) { const den = track.dir.dot(A_.pa); if (Math.abs(den) > 1e-6) { const c = r.base.clone().addScaledVector(track.dir, A_.S.clone().sub(r.base).dot(A_.pa) / den); if (c.distanceTo(raw) < tol * 2.5) q = c; } }
    if (!q) { if (st.gridSnap) along = Math.round(along / st.snapStep) * st.snapStep; q = A_.S.clone().addScaledVector(A_.ax, along); } lines = [[A_.S, q]]; if (r.base && track && track.dir) lines.push([r.base, q]); }
  return { p: q, lines, track: { kind: 'SmartTrack', len: q.distanceTo(A_.S), deg: null } }; }
def('SmartTrack', async () => { st.smart = !st.smart; syncStatus(); log(`SmartTrack ${st.smart ? 'on: rest the cursor on a snap point to mark it, then follow the guide lines' : 'off'}.`); });

/* ---------- gumball align and relocate, layer tree and line types, construction and clipping planes, curve tools, history, docking ---------- */
var histBusy = false, histAny = false;
const GEO = ['p', 'pts', 'closed', 'c', 'u', 'v', 'a0', 'a1', 'dir', 'smooth', 'a', 'b', 'off', 'd', 'n', 'data', 'cdata', 'm', 's', 'h', 'x', 'y', 'deg', 'interp'];
function histUpdate(id, depth, skip) { if (!histAny || depth > 8) return; const src = byId(id); if (!src) return;
  doc.objects.forEach(c => { if (!c.hist || c.hist.src !== id || (skip && skip.has(c.id))) return;
    if (c.hist.kind === 'xform') { GEO.forEach(k => delete c[k]); GEO.forEach(k => { if (src[k] !== undefined) c[k] = JSON.parse(JSON.stringify(src[k])); }); c.type = src.type; xform(c, new THREE.Matrix4().fromArray(c.hist.m)); }
    else if (c.hist.kind === 'extrude') { if (!(src.type === 'circle' || (src.type === 'polyline' && src.closed && src.pts.length > 2))) return; c.pts = (src.type === 'circle' ? arcPts(src) : src.pts.map(T)).map(A); c.smooth = src.type === 'circle'; }
    buildVisual(c); dirty = true; histUpdate(c.id, depth + 1, skip); }); }
def('History', async () => { st.history = !st.history; syncStatus(); log(`Record History ${st.history ? 'on: copies, mirrors, arrays and extrusions made now will follow their source object' : 'off'}.`); }, ['recordhistory']);
def('HistoryPurge', async () => { const ids = await getObjects('Select objects to cut loose from their source'); let n = 0; ids.forEach(id => { const o = byId(id); if (o.hist) { delete o.hist; n++; } }); dirty = true; log(`${n} object${n === 1 ? '' : 's'} cut loose.`); });
// gumball alignment and origin
st.gumAlign = 'world';
function gumAxes() { const cols = ['#d6362b', '#2e9e4f', '#2f6fde']; let ax = [V(1, 0, 0), V(0, 1, 0), V(0, 0, 1)];
  if (st.gumAlign === 'cplane') ax = [av.cp.x.clone(), av.cp.y.clone(), av.cp.n.clone()];
  else if (st.gumAlign === 'object') { const o = byId([...sel][0]), G = o && o.group && doc.groups[o.group], cols3 = M => [0, 1, 2].map(i => V().setFromMatrixColumn(M, i).normalize());
    if (G && G.m) ax = cols3(new THREE.Matrix4().fromArray(G.m)); else if (o && o.type === 'extrusion') { const p = o.pts.map(T), z = T(o.dir).normalize(), x = p[1].clone().sub(p[0]); x.addScaledVector(z, -x.dot(z)).normalize(); ax = [x, z.clone().cross(x), z]; } else if (o && o.m) ax = cols3(new THREE.Matrix4().fromArray(o.m)); }
  return ax.map((a, i) => ['XYZ'[i], a, cols[i]]); }
function gumCenter() { if (st.gumAt) return st.gumAt.clone(); const b = bboxOf([...sel]); return b.isEmpty() ? null : b.getCenter(V()); }
def('GumballRelocate', async () => { if (!sel.size) return log('Select something first.'); const p = await needPoint('New origin for the gumball'); st.gumAt = p; draw(); log('Gumball origin moved. GumballReset puts it back at the centre.'); });
def('GumballReset', async () => { st.gumAt = null; draw(); });
function gumMenu() { popup($('#b-gum'), (add, sep) => { add(st.gumball ? 'Turn gumball off' : 'Turn gumball on', () => run('Gumball')); sep('Align to'); [['world', 'World'], ['cplane', 'Construction plane'], ['object', 'Object']].forEach(([k, t]) => add(t, () => { st.gumAlign = k; draw(); }, st.gumAlign === k)); sep('Origin'); add('Relocate origin…', () => run('GumballRelocate')); add('Reset origin', () => run('GumballReset')); }, true); }
// layers: tree, line types
const LTYPES = { Continuous: null, Dashed: [0.5, 0.25], Hidden: [0.25, 0.125], Center: [1.25, 0.25], Dots: [0.04, 0.16] };
const layerBy = n => doc.layers.find(l => l.name === n);
function layVis(l) { let g = 0; while (l && g++ < 20) { if (!l.visible) return false; l = l.parent ? layerBy(l.parent) : null; } return true; }
function layLock(l) { let g = 0; while (l && g++ < 20) { if (l.locked) return true; l = l.parent ? layerBy(l.parent) : null; } return false; }
function layerMenu(l, anchor) { popup(anchor, (add, sep) => {
  add('Rename…', async () => { const n = await askName('Rename layer', l.name); if (!n || n === l.name) return; if (layerBy(n)) return log(`There is already a layer named ${n}.`, true); doc.objects.forEach(o => { if (o.layer === l.name) o.layer = n; }); doc.layers.forEach(x => { if (x.parent === l.name) x.parent = n; }); if (doc.current === l.name) doc.current = n; l.name = n; dirty = true; commit(); });
  add('Add sublayer…', async () => { const n = await askName('New sublayer of ' + l.name, l.name + ' ' + (doc.layers.filter(x => x.parent === l.name).length + 1)); if (!n) return; if (layerBy(n)) return log(`There is already a layer named ${n}.`, true); doc.layers.push({ name: n, color: l.color, visible: true, parent: l.name }); dirty = true; commit(); });
  sep('Line type'); Object.keys(LTYPES).forEach(k => add(k, () => { l.ltype = k; dirty = true; rebuildAll(); commit(); }, (l.ltype || 'Continuous') === k));
  sep('Print'); add(`Print width: ${l.pw ? l.pw + ' mm' : 'default'}…`, async () => { const n = await askName('Print width in millimetres (empty for default)', l.pw ? String(l.pw) : ''); if (n === null) return; const w = parseFloat(n); if (w > 0) l.pw = w; else delete l.pw; dirty = true; commit(); });
  sep('');
  add('Delete layer', () => { if (doc.layers.length < 2) return log('A drawing needs at least one layer.', true); if (doc.layers.some(x => x.parent === l.name)) return log(`Layer ${l.name} has sublayers. Delete those first.`, true); const n = doc.objects.filter(o => o.layer === l.name).length; if (n) return log(`Layer ${l.name} still has ${n} object${n > 1 ? 's' : ''}. Move or delete them first.`, true); doc.layers.splice(doc.layers.indexOf(l), 1); if (doc.current === l.name) doc.current = doc.layers[0].name; dirty = true; commit(); }); }); }
// construction planes
def('CPlane', async () => { const v = av, r = await getPoint('New origin for the construction plane, or choose an option', { options: ['3Point', 'Face', 'World'] });
  if (r.opt === 'World') { v.cpKeep = false; v.cp = v.ortho && VIEWDEFS[v.name] ? VIEWDEFS[v.name].cp : CP[0]; draw(); return log(`The ${v.name} viewport is back on its standard construction plane.`); }
  if (r.opt === 'Face') { const f = await ask({ kind: 'face', prompt: 'Click a face to put the construction plane on' }), F = faceAt(f.v, f.x, f.y); if (!F) throw new Cancel(); v.cp = { o: F.on(F.u0, F.w0), x: F.u.clone(), y: F.w.clone(), n: F.n.clone() }; draw(); return log('Construction plane set on that face, with its origin at the lower left corner.'); }
  if (r.opt === '3Point') { const o = await needPoint('Origin of the plane'), px = await needPoint('Point on the X axis', { base: o, preview: p => [[o, p]] }), py = await needPoint('Point on the Y side', { base: o, preview: p => [[o, px], [o, p]] }), x = px.clone().sub(o).normalize(), n = x.clone().cross(py.clone().sub(o)).normalize(); if (!(n.lengthSq() > 0.5)) { log('Those three points are in a line.', true); throw new Cancel(); } v.cp = { o, x, y: n.clone().cross(x), n }; draw(); return log('Construction plane set from three points.'); }
  if (!r.pt) throw new Cancel(); v.cp = { o: r.pt, x: v.cp.x.clone(), y: v.cp.y.clone(), n: v.cp.n.clone() }; draw(); log(`Construction plane origin moved in the ${v.name} viewport. Typed coordinates now start from there.`); });
// clipping plane (per viewport)
const NOCLIP = [];
def('ClippingPlane', async () => { const v = av, r = await ask({ kind: 'option', prompt: `Section cut for the ${v.name} viewport: which direction should it face?`, options: v.clip ? ['X', 'Y', 'Z', 'Flip', 'Off'] : ['X', 'Y', 'Z'] });
  if (r.opt === 'Off') { v.clip = null; draw(); return log('Section cut removed.'); } if (r.opt === 'Flip') { v.clip.negate(); draw(); return; } if (!r.opt) throw new Cancel();
  const n = { X: V(1, 0, 0), Y: V(0, 1, 0), Z: V(0, 0, 1) }[r.opt], p = await needPoint('Pick where the cut goes'); v.clip = new THREE.Plane().setFromNormalAndCoplanarPoint(n, p); draw(); log(`Section cut placed. Everything on the minus ${r.opt} side is hidden in this viewport. Run ClippingPlane again to flip or remove it.`); }, ['section', 'clip']);
// curve tools
function evenPts(o, n) { const l = tess(o).L[0], p = l.pts.slice(); if (l.closed) p.push(l.pts[0]); const cum = [0]; for (let i = 1; i < p.length; i++) cum.push(cum[i - 1] + p[i].distanceTo(p[i - 1])); const tot = cum[cum.length - 1], out = []; for (let k = 0; k < n; k++) { const d = tot * k / (n - 1); let i = 1; while (i < cum.length - 1 && cum[i] < d) i++; const seg = cum[i] - cum[i - 1]; out.push(p[i - 1].clone().lerp(p[i], seg > 0 ? (d - cum[i - 1]) / seg : 0)); } return out; }
def('Rebuild', async () => { const ids = await getObjects('Select curves to rebuild', isCurve); const n = Math.round(await getNumber('Number of points', st.rebN || 10, { plain: true })); if (!(n >= 2)) throw new Cancel(); st.rebN = n; const out = ids.map(id => { const o = byId(id), pts = evenPts(o, n).map(A), nid = addObj({ type: 'spline', pts, deg: 3, interp: true, layer: o.layer, name: o.name }).id; removeObj(id); return nid; }); setSel(out); log(`Rebuilt ${out.length} curve${out.length > 1 ? 's' : ''} as smooth curves through ${n} points.`); });
def('BlendCrv', async () => { const pick = async msg => { for (;;) { const r = await getPoint(msg, { nosnap: true }); if (!r.pt) throw new Cancel(); const s = toScreen(r.pt, av), o = byId(pickObject(av, s.x, s.y, 16)); if (!isCurve(o) || tess(o).L[0].closed) { log('Click an open curve near one of its ends.'); continue; } const p = tess(o).L[0].pts, atEnd = r.pt.distanceTo(p[p.length - 1]) < r.pt.distanceTo(p[0]); return atEnd ? { e: p[p.length - 1], t: p[p.length - 1].clone().sub(p[p.length - 2]).normalize(), layer: o.layer } : { e: p[0], t: p[0].clone().sub(p[1]).normalize(), layer: o.layer }; } };
  const a = await pick('Click the first curve near the end to blend from'), b = await pick('Click the second curve near the end to blend to'), k = a.e.distanceTo(b.e) / 3; if (k < 1e-9) throw new Cancel();
  setSel([addObj({ type: 'spline', deg: 3, interp: false, layer: a.layer, pts: [A(a.e), A(a.e.clone().addScaledVector(a.t, k)), A(b.e.clone().addScaledVector(b.t, k)), A(b.e)] }).id]); log('Blend curve added. It leaves each curve along its end direction.'); }, ['blend']);
// panel docking
function applyDock(d) { st.dock = Object.assign({ side: 'right', w: 300 }, d || {}); const m = $('#main'); m.classList.toggle('dockleft', st.dock.side === 'left'); m.classList.toggle('nopanel', st.dock.side === 'none'); m.style.setProperty('--sidew', Math.max(220, Math.min(640, st.dock.w)) + 'px'); try { localStorage.setItem('amario-cad-layout', JSON.stringify(st.dock)); } catch (e) {} resize(); }
function dockMenu() { popup($('#panelbtn'), (add, sep) => { sep('Side panel'); [['right', 'Dock on the right'], ['left', 'Dock on the left'], ['none', 'Hide the panel']].forEach(([k, t]) => add(t, () => applyDock({ side: k, w: st.dock.w }), st.dock.side === k)); add('Reset width', () => applyDock({ side: st.dock.side, w: 300 })); }, true); }
$('#split').addEventListener('pointerdown', e => { e.preventDefault(); const x0 = e.clientX, w0 = st.dock.w, sg = st.dock.side === 'left' ? 1 : -1, mv = ev => applyDock({ side: st.dock.side, w: w0 + sg * (ev.clientX - x0) }), up = () => { removeEventListener('pointermove', mv); removeEventListener('pointerup', up); }; addEventListener('pointermove', mv); addEventListener('pointerup', up); });
def('Panels', async () => dockMenu()); CMD.panels.quiet = true;

/* ---------- surfaces from curves: revolve, loft, sweep ---------- */
const curvePts = o => tess(o).L[0].pts.map(q => q.clone()), crvClosed = o => !!tess(o).L[0].closed;
function triVol(f) { let v = 0; for (let i = 0; i < f.length; i += 9) v += f[i] * (f[i + 4] * f[i + 8] - f[i + 5] * f[i + 7]) - f[i + 1] * (f[i + 3] * f[i + 8] - f[i + 5] * f[i + 6]) + f[i + 2] * (f[i + 3] * f[i + 7] - f[i + 4] * f[i + 6]); return v / 6; }
function flipTris(f, from = 0, to = f.length) { for (let i = from; i < to; i += 9) for (let k = 0; k < 3; k++) { const s = f[i + 3 + k]; f[i + 3 + k] = f[i + 6 + k]; f[i + 6 + k] = s; } return f; }
function isWatertight(f) { const m = new Map(), k = i => Math.round(f[i] * 1e4) + ',' + Math.round(f[i + 1] * 1e4) + ',' + Math.round(f[i + 2] * 1e4); for (let i = 0; i < f.length; i += 9) { const ks = [k(i), k(i + 3), k(i + 6)]; for (let j = 0; j < 3; j++) { const a = ks[j], b = ks[(j + 1) % 3]; if (a === b) continue; const key = a < b ? a + '|' + b : b + '|' + a; m.set(key, (m.get(key) || 0) + 1); } } for (const c of m.values()) if (c !== 2) return false; return m.size > 0; }
function addSurface(f, name, layer) { f = new Float32Array(f); const solid = isWatertight(f); if (solid && triVol(f) < 0) flipTris(f); const o = trisToObj(f, name); if (solid) o.part = true; if (layer) o.layer = layer; return addObj(o); }
function skin(secs, loop, wrap) { const f = [], m = secs[0].length, n = secs.length, tri = (a, b, c) => { if (a.distanceToSquared(b) < 1e-16 || b.distanceToSquared(c) < 1e-16 || a.distanceToSquared(c) < 1e-16) return; f.push(a.x, a.y, a.z, b.x, b.y, b.z, c.x, c.y, c.z); };
  for (let i = 0; i < (wrap ? n : n - 1); i++) { const s = secs[i], t = secs[(i + 1) % n]; for (let k = 0; k < (loop ? m : m - 1); k++) { const k2 = (k + 1) % m; tri(s[k], s[k2], t[k2]); tri(s[k], t[k2], t[k]); } } return f; }
function capTris(pts, f, out) { if (pts.length < 3) return; const n = newell(pts).normalize(), u = (Math.abs(n.x) < 0.9 ? V(1, 0, 0) : V(0, 1, 0)).cross(n).normalize(), w = n.clone().cross(u); const c2 = pts.map(p => new THREE.Vector2(p.dot(u), p.dot(w)));
  THREE.ShapeUtils.triangulateShape(c2, []).forEach(t => { const [a, b, c] = t.map(i => pts[i]), nn = b.clone().sub(a).cross(c.clone().sub(a)); (nn.dot(out) < 0 ? [a, c, b] : [a, b, c]).forEach(p => f.push(p.x, p.y, p.z)); }); }
function skinSolid(secs, loop, wrap, name, layer) { const f = skin(secs, loop, wrap); if (loop && secs.length > 1) { const c0 = centroid(secs[0]), c1 = centroid(secs[1]); if (newell(secs[0]).dot(c1.clone().sub(c0)) < 0) flipTris(f); if (!wrap) { const L = secs.length - 1; capTris(secs[0], f, c0.clone().sub(c1)); capTris(secs[L], f, centroid(secs[L]).sub(centroid(secs[L - 1]))); } } return addSurface(f, name, layer); }
def('Revolve', async () => { const ids = await getObjects('Select curves to revolve, then Done', isCurve); const a = await needPoint('Start of revolve axis'), b = await needPoint('End of revolve axis', { base: a, preview: p => [[a, p]] }); if (a.distanceTo(b) < 1e-9) throw new Cancel();
  const ang = await getNumber('Angle', 360, { angle: true }), full = Math.abs(ang) >= 359.999, d = b.clone().sub(a).normalize(), N = full ? 48 : Math.max(2, Math.ceil(48 * Math.abs(ang) / 360)), out = [];
  ids.forEach(id => { const o = byId(id), pts = curvePts(o), loop = crvClosed(o), secs = []; for (let i = 0; i < (full ? N : N + 1); i++) { const q = new THREE.Quaternion().setFromAxisAngle(d, (full ? Math.PI * 2 : ang * Math.PI / 180) * i / N); secs.push(pts.map(p => p.clone().sub(a).applyQuaternion(q).add(a))); } out.push(skinSolid(secs, loop, full, 'Revolve', o.layer).id); });
  setSel(out); log(`Revolved ${out.length} curve${out.length > 1 ? 's' : ''}.`); }, ['rev']);
def('Loft', async () => { const ids = await getObjects('Select curves to loft in order, then Done', isCurve); if (ids.length < 2) { log('Loft needs at least two curves.'); throw new Cancel(); } const os = ids.map(byId), closed = crvClosed(os[0]); if (os.some(o => crvClosed(o) !== closed)) { log('Loft the closed curves and the open curves separately.', true); throw new Cancel(); }
  const M = 64; let secs = os.map(o => closed ? evenPts(o, M + 1).slice(0, M) : evenPts(o, M));
  for (let i = 1; i < secs.length; i++) { const p = secs[i - 1]; let c = secs[i]; if (closed) { if (newell(p).dot(newell(c)) < 0) c = c.slice().reverse(); let best = 0, bd = Infinity; for (let s = 0; s < M; s++) { let d = 0; for (let k = 0; k < M; k += 8) d += p[k].distanceToSquared(c[(k + s) % M]); if (d < bd) { bd = d; best = s; } } c = c.map((_, k) => c[(k + best) % M]); } else if (p[0].distanceTo(c[0]) + p[M - 1].distanceTo(c[M - 1]) > p[0].distanceTo(c[M - 1]) + p[M - 1].distanceTo(c[0])) c = c.slice().reverse(); secs[i] = c; }
  if (secs.length > 2) { const steps = (secs.length - 1) * 8, cols = secs[0].map((_, k) => new THREE.CatmullRomCurve3(secs.map(s => s[k])).getPoints(steps)); secs = []; for (let i = 0; i <= steps; i++) secs.push(cols.map(c => c[i])); }
  const o = skinSolid(secs, closed, false, 'Loft', os[0].layer); setSel([o.id]); log(o.part ? 'Loft made a closed solid.' : 'Loft made a surface.'); });
def('Sweep1', async () => { setSel([]); const rail = byId((await getObjects('Select the rail curve, then Done', isCurve))[0]); setSel([]); const prof = byId((await getObjects('Select the cross-section curve, then Done', o => isCurve(o) && o.id !== rail.id))[0]);
  let R = curvePts(rail); const wrap = crvClosed(rail), loop = crvClosed(prof); R = R.filter((p, i) => i === 0 || p.distanceTo(R[i - 1]) > 1e-9); const n = R.length, segs = wrap ? n : n - 1; if (segs < 1) throw new Cancel();
  const dir = i => R[(i + 1) % n].clone().sub(R[i]).normalize(), plane = j => { if (!wrap && j === 0) return dir(0); if (!wrap && j === n - 1) return dir(n - 2); const s = dir((j - 1 + n) % n).add(dir(j % n)); return s.lengthSq() < 1e-9 ? dir(j % n) : s.normalize(); };
  const proj = (pts, d, o, nn) => pts.map(p => { const den = d.dot(nn); return Math.abs(den) < 1e-9 ? p.clone() : p.clone().addScaledVector(d, o.clone().sub(p).dot(nn) / den); });
  const secs = [wrap ? proj(curvePts(prof), dir(0), R[0], plane(0)) : curvePts(prof)]; for (let j = 1; j < (wrap ? n : n); j++) secs.push(proj(secs[j - 1], dir(j - 1), R[j], plane(j)));
  const o = skinSolid(secs, loop, wrap, 'Sweep', prof.layer); setSel([o.id]); log(o.part ? 'Sweep made a closed solid.' : 'Sweep made a surface.'); }, ['sweep']);
/* ---------- solid edges: pick, move, fillet, chamfer; vertex grips ---------- */
const solidTris = o => o.type === 'mesh' ? meshWorld(o) : extrusionTris(o);
function featureEdges(o) { const P = solidTris(o), m = new Map(), key = i => Math.round(P[i] * 1e4) + ',' + Math.round(P[i + 1] * 1e4) + ',' + Math.round(P[i + 2] * 1e4), pt = i => V(P[i], P[i + 1], P[i + 2]);
  for (let i = 0; i < P.length; i += 9) { const q = [pt(i), pt(i + 3), pt(i + 6)], nn = q[1].clone().sub(q[0]).cross(q[2].clone().sub(q[0])); if (nn.lengthSq() < 1e-18) continue; nn.normalize(); const ks = [key(i), key(i + 3), key(i + 6)];
    for (let j = 0; j < 3; j++) { const a = ks[j], b = ks[(j + 1) % 3]; if (a === b) continue; const k = a < b ? a + '|' + b : b + '|' + a; let e = m.get(k); if (!e) m.set(k, e = { a: q[j], b: q[(j + 1) % 3], ns: [], opp: [] }); e.ns.push(nn); e.opp.push(q[(j + 2) % 3]); } }
  return [...m.values()].filter(e => e.ns.length === 2 && e.ns[0].dot(e.ns[1]) < 0.9995); }
function edgeAt(v, x, y, tol = 14) { let best = null, bd = tol; doc.objects.forEach(o => { if (!isSolid(o) || !shown(o) || isLocked(o)) return; const E = featureEdges(o); E.forEach(e => { const a = toScreen(e.a, v), b = toScreen(e.b, v); if (a.z > 1 || b.z > 1) return; const d = segD(x, y, a, b).d, z = a.z + b.z; if (d < tol && (!best || d < bd - 3 || (d < bd + 3 && z < best.z))) { bd = Math.min(bd, d); best = { o, e, E, z }; } }); }); if (!best) return null;
  const { o, e, E } = best, d = e.b.clone().sub(e.a).normalize(), same = f => (f.ns[0].dot(e.ns[0]) > 0.999 && f.ns[1].dot(e.ns[1]) > 0.999) || (f.ns[0].dot(e.ns[1]) > 0.999 && f.ns[1].dot(e.ns[0]) > 0.999); let a = e.a.clone(), b = e.b.clone(), grew = true; const used = new Set([e]);
  while (grew) { grew = false; for (const f of E) { if (used.has(f) || !same(f) || Math.abs(f.b.clone().sub(f.a).normalize().dot(d)) < 0.9999) continue; for (const [p, q] of [[f.a, f.b], [f.b, f.a]]) { if (p.distanceTo(b) < 1e-5) { b = q.clone(); used.add(f); grew = true; } else if (p.distanceTo(a) < 1e-5) { a = q.clone(); used.add(f); grew = true; } } } }
  const perp = p => { const w = p.clone().sub(e.a); return w.addScaledVector(d, -w.dot(d)).normalize(); };
  return { id: o.id, a, b, d: b.clone().sub(a).normalize(), n1: e.ns[0], n2: e.ns[1], t1: perp(e.opp[0]), t2: perp(e.opp[1]), convex: e.ns[0].dot(e.opp[1].clone().sub(e.a)) < -1e-9 }; }
function showEdges(list) { showFace(list.length ? { edges: list.map(E => [E.a, E.b]) } : null); draw(); }
async function pickEdges(prompt, one) { const out = []; if (st.preEdge) { out.push(st.preEdge); st.preEdge = null; showEdges(out); if (one) return out; }
  try { for (;;) { const r = await ask({ kind: 'face', prompt: out.length ? prompt + ' (Enter when done)' : prompt, enter: true }); if (!r.v) break; const E = edgeAt(r.v, r.x, r.y); if (!E) { log('No edge there. Click on an edge of a solid.'); continue; } out.push(E); showEdges(out); if (one) break; } } catch (e) { showEdges([]); throw e; }
  if (!out.length) { showEdges([]); throw new Cancel(); } return out; }
async function edgeCut(E, size, round) { const o = byId(E.id); if (!o) return false; if (!E.convex) { log('That edge is an inside corner, which cannot be filleted or chamfered yet.', true); return false; }
  const phi = Math.acos(Math.max(-1, Math.min(1, E.t1.dot(E.t2)))), del = 0.01, P = E.a.clone().addScaledVector(E.d, -0.002), apex = P.clone().addScaledVector(E.n1.clone().add(E.n2).normalize(), del * 3); let pts;
  if (round) { const L = size / Math.tan(phi / 2), T1 = P.clone().addScaledVector(E.t1, L), T2 = P.clone().addScaledVector(E.t2, L), C = P.clone().addScaledVector(E.t1.clone().add(E.t2).normalize(), size / Math.sin(phi / 2)), u1 = T1.clone().sub(C), u2 = T2.clone().sub(C), th = Math.PI - phi, N = 12; pts = [apex, T2.clone().addScaledVector(E.n2, del)];
    for (let k = 0; k <= N; k++) { const s = k / N; pts.push(C.clone().addScaledVector(u2, Math.sin((1 - s) * th) / Math.sin(th)).addScaledVector(u1, Math.sin(s * th) / Math.sin(th))); } pts.push(T1.clone().addScaledVector(E.n1, del)); }
  else { const A1 = P.clone().addScaledVector(E.t1, size), B1 = P.clone().addScaledVector(E.t2, size), w = B1.clone().sub(A1).normalize(); pts = [apex, B1.clone().addScaledVector(w, del), A1.clone().addScaledVector(w, -del)]; }
  await ensureKernel(); const cut = { type: 'extrusion', pts: pts.map(A), dir: A(E.d.clone().multiplyScalar(E.a.distanceTo(E.b) + 0.004)) }; let m1, m2, r;
  try { m1 = toMan(o); m2 = toMan(cut); r = K.Manifold.difference([m1, m2]); if (r.numTri() === 0) throw new Error('nothing left'); becomeMesh(o, fromMan(r)); return true; } catch (e) { log('That edge could not be cut: ' + e.message, true); return false; } finally { [m1, m2, r].forEach(m => { try { m && m.delete(); } catch (e) {} }); } }
def('FilletEdge', async () => { const Es = await pickEdges('Pick edges to fillet'), r = await getNumber('Fillet radius', st.lastFillet || 0.25); showEdges([]); if (!(r > 0)) throw new Cancel(); st.lastFillet = r; let n = 0; for (const E of Es) if (await edgeCut(E, r, true)) n++; log(`Filleted ${n} edge${n === 1 ? '' : 's'} at ${fmt(r)}.`); }, ['filletedge']);
def('ChamferEdge', async () => { const Es = await pickEdges('Pick edges to chamfer'), r = await getNumber('Chamfer distance', st.lastChamfer || 0.125); showEdges([]); if (!(r > 0)) throw new Cancel(); st.lastChamfer = r; let n = 0; for (const E of Es) if (await edgeCut(E, r, false)) n++; log(`Chamfered ${n} edge${n === 1 ? '' : 's'} at ${fmt(r)}.`); }, ['chamferedge']);
function moveVerts(o, test, delta) { const f = new Float32Array(solidTris(o)); let n = 0; const p = V(); for (let i = 0; i < f.length; i += 3) { p.set(f[i], f[i + 1], f[i + 2]); if (test(p)) { f[i] += delta.x; f[i + 1] += delta.y; f[i + 2] += delta.z; n++; } } becomeMesh(o, f); return n; }
const onSeg = (p, a, b) => { const ab = b.clone().sub(a), t = Math.max(0, Math.min(1, p.clone().sub(a).dot(ab) / ab.lengthSq())); return p.distanceTo(a.clone().addScaledVector(ab, t)) < 1e-4; };
def('MoveEdge', async () => { const E = (await pickEdges('Pick the edge to move', true))[0]; const L = [[E.a, E.b]]; let a, b; try { a = await needPoint('Point to move from'); b = await needPoint('Point to move to', { base: a, preview: p => { const d = p.clone().sub(a); return [[a, p], [E.a.clone().add(d), E.b.clone().add(d)]]; } }); } finally { showEdges([]); }
  const o = byId(E.id); if (!o) throw new Cancel(); moveVerts(o, p => onSeg(p, E.a, E.b), b.clone().sub(a)); log('Edge moved. The solid is now a mesh solid.'); }, ['moveedge']);
let gripKey = null; addEventListener('pointerdown', () => { gripKey = null; }, true);
function solidGrips(o) { const P = solidTris(o), seen = new Map(); for (let i = 0; i < P.length; i += 3) { const k = Math.round(P[i] * 1e4) + ',' + Math.round(P[i + 1] * 1e4) + ',' + Math.round(P[i + 2] * 1e4); if (!seen.has(k)) seen.set(k, [P[i], P[i + 1], P[i + 2]]); if (seen.size > 400) return []; }
  return [...seen.values()].map(p0 => ({ get: () => p0, set: q => { if (!gripKey || gripKey.id !== o.id || gripKey.key !== o.data) { becomeMesh(o, new Float32Array(solidTris(o))); delete o.m; gripKey = { id: o.id, key: o.data }; } const f = MESH.get(o.data); for (let i = 0; i < f.length; i += 3) if (Math.abs(f[i] - p0[0]) < 1e-4 && Math.abs(f[i + 1] - p0[1]) < 1e-4 && Math.abs(f[i + 2] - p0[2]) < 1e-4) { f[i] = q[0]; f[i + 1] = q[1]; f[i + 2] = q[2]; } p0 = [q[0], q[1], q[2]]; touch(o); } })); }
function arcGrips(o) { const c = () => T(o.c), at = a => T(o.c).addScaledVector(T(o.u), Math.cos(a)).addScaledVector(T(o.v), Math.sin(a)), angOf = q => { const w = T(q).sub(c()), r = T(o.u).length(); return Math.atan2(w.dot(T(o.v)) / r, w.dot(T(o.u)) / r); }, setR = q => { const r0 = T(o.u).length(), r1 = T(q).distanceTo(c()); if (r1 > 1e-6) { o.u = A(T(o.u).multiplyScalar(r1 / r0)); o.v = A(T(o.v).multiplyScalar(r1 / r0)); } };
  return [{ get: () => o.c, set: q => { o.c = q; } }, { get: () => A(at(o.a0)), set: q => { let a = angOf(q); while (a > o.a1) a -= Math.PI * 2; o.a0 = a; setR(q); } }, { get: () => A(at(o.a1)), set: q => { let a = angOf(q); while (a < o.a0) a += Math.PI * 2; o.a1 = a; setR(q); } }]; }
try { indexedDB.deleteDatabase('amario-cad'); } catch (e) {} // an earlier version kept a copy of a loaded script on the device; clear it
/* ---------- point cloud tools: snap, crop, section, reduce, colour, LAS import ---------- */
function cloudNearest(o, v, x, y, tol) { const P = tess(o).P, m = new THREE.Matrix4().multiplyMatrices(v.cam.projectionMatrix, v.cam.matrixWorldInverse).elements, stp = Math.max(1, Math.ceil(P.length / 3 / 1.5e6)) * 3; let bd = tol * tol, bi = -1;
  for (let i = 0; i < P.length; i += stp) { const X = P[i], Y = P[i + 1], Z = P[i + 2], w = m[3] * X + m[7] * Y + m[11] * Z + m[15]; if (w <= 0) continue; const sx = ((m[0] * X + m[4] * Y + m[8] * Z + m[12]) / w + 1) / 2 * v.w - x, sy = (1 - (m[1] * X + m[5] * Y + m[9] * Z + m[13]) / w) / 2 * v.h - y, d = sx * sx + sy * sy; if (d < bd) { bd = d; bi = i; } }
  return bi < 0 ? null : { p: V(P[bi], P[bi + 1], P[bi + 2]), d: Math.sqrt(bd) }; }
const cloudCols = o => (o.cdata && MESH.get(o.cdata)) || null;
function cloudKeep(o, test) { const P = meshWorld(o), C = cloudCols(o), pos = [], col = [], q = V(); for (let i = 0; i < P.length; i += 3) if (test(q.set(P[i], P[i + 1], P[i + 2]), i)) { pos.push(P[i], P[i + 1], P[i + 2]); if (C) col.push(C[i], C[i + 1], C[i + 2]); } return { pos: new Float32Array(pos), col: C ? new Float32Array(col) : null }; }
function cloudSet(o, r) { o.data = putMesh(r.pos); if (r.col) o.cdata = putMesh(r.col); else delete o.cdata; delete o.m; delete o.cdata0; touch(o); }
const getClouds = async msg => (await getObjects(msg, o => o.type === 'cloud')).map(byId);
def('PointCloudCrop', async () => { const cs = await getClouds('Select point clouds to crop, then Done'), cp = cpx(), a = await needPoint('First corner of the crop window'), b = await needPoint('Opposite corner', { preview: p => [{ pts: rectPts(a, p, cp), closed: true }] });
  const r = await ask({ kind: 'option', prompt: 'Keep the points', options: ['Inside', 'Outside'], enter: true }), inside = r.opt !== 'Outside', ax = a.dot(cp.x), ay = a.dot(cp.y), bx = b.dot(cp.x), by = b.dot(cp.y), x0 = Math.min(ax, bx), x1 = Math.max(ax, bx), y0 = Math.min(ay, by), y1 = Math.max(ay, by); let before = 0, after = 0;
  cs.forEach(o => { before += MESH.get(o.data).length / 3; const k = cloudKeep(o, p => { const u = p.dot(cp.x), w = p.dot(cp.y); return (u >= x0 && u <= x1 && w >= y0 && w <= y1) === inside; }); if (!k.pos.length) { removeObj(o.id); return; } after += k.pos.length / 3; cloudSet(o, k); }); dirty = true; log(`Cropped: kept ${after.toLocaleString()} of ${before.toLocaleString()} points. The window runs the full depth of the view.`); }, ['cropcloud']);
def('PointCloudSection', async () => { const cs = await getClouds('Select point clouds to cut a section through, then Done'), cp = cpx(), a = await needPoint('Start of the section line'), b = await needPoint('End of the section line', { base: a, preview: p => [[a, p]] }); if (a.distanceTo(b) < 1e-9) throw new Cancel();
  const t = await getNumber('Slice thickness', st.lastSlice || 1); if (!(t > 0)) throw new Cancel(); st.lastSlice = t; const d = b.clone().sub(a).normalize(), nrm = cp.n.clone().cross(d).normalize(), k0 = a.dot(nrm), out = [];
  cs.forEach(o => { const k = cloudKeep(o, p => Math.abs(p.dot(nrm) - k0) <= t / 2); if (!k.pos.length) return; const s = makeCloud(k.pos, k.col, (o.name || 'Point cloud') + ' section'); s.layer = o.layer; out.push(addObj(s).id); }); if (!out.length) return log('No points lie within that slice. Try a thicker slice.'); setSel(out); dirty = true; log(`Made ${out.length} section cloud${out.length > 1 ? 's' : ''}, ${fmt(t)} thick. Hide the full cloud and trace over the section with Osnap on.`); }, ['cloudsection']);
def('PointCloudReduce', async () => { const cs = await getClouds('Select point clouds to thin out, then Done'); const diag = tess(cs[0]).bb.getSize(V()).length(), g = await getNumber('Minimum spacing between points', Math.max(0.01, Math.round(diag / 400 * 100) / 100)); if (!(g > 0)) throw new Cancel(); let before = 0, after = 0;
  cs.forEach(o => { before += MESH.get(o.data).length / 3; const seen = new Set(), k = cloudKeep(o, p => { const key = Math.round(p.x / g) + ',' + Math.round(p.y / g) + ',' + Math.round(p.z / g); if (seen.has(key)) return false; seen.add(key); return true; }); after += k.pos.length / 3; cloudSet(o, k); }); dirty = true; log(`Reduced from ${before.toLocaleString()} to ${after.toLocaleString()} points.`); }, ['reducecloud']);
def('PointCloudColor', async () => { const cs = await getClouds('Select point clouds to recolour, then Done'), r = await ask({ kind: 'option', prompt: 'Colour the points by', options: ['Elevation', 'Original', 'Layer'], enter: true }), mode = r.opt || 'Elevation';
  cs.forEach(o => { if (o.cdata0 === undefined) o.cdata0 = o.cdata || null; if (mode === 'Original') { if (o.cdata0) o.cdata = o.cdata0; else delete o.cdata; } else if (mode === 'Layer') delete o.cdata; else { const P = meshWorld(o), bb = tess(o).bb, z0 = bb.min.z, dz = Math.max(bb.max.z - z0, 1e-9), C = new Float32Array(P.length), c = new THREE.Color(); for (let i = 0; i < P.length; i += 3) { c.setHSL(0.66 * (1 - (P[i + 2] - z0) / dz), 0.9, 0.5); C[i] = c.r; C[i + 1] = c.g; C[i + 2] = c.b; } o.cdata = putMesh(C); } touch(o); }); dirty = true; repaintAll(); log(mode === 'Elevation' ? 'Coloured by height: blue is lowest, red is highest.' : mode === 'Original' ? 'Scan colours restored.' : 'Points now take their layer colour.'); }, ['cloudcolor']);
/* ---------- E57 scans (ASTM E2807): pages of 1024 bytes with a checksum, an XML index at the end, packed points in between ---------- */
const CLOUD_LIMIT = 3e6;
async function parseE57(file, name) {
  const H = new DataView(await file.slice(0, 48).arrayBuffer()); if (H.byteLength < 48 || String.fromCharCode(...new Uint8Array(H.buffer, 0, 8)) !== 'ASTM-E57') throw new Error('this is not an E57 file');
  const u64 = (d, o) => d.getUint32(o, true) + d.getUint32(o + 4, true) * 4294967296, xmlAt = u64(H, 24), xmlLen = u64(H, 32), PS = u64(H, 40), PL = PS - 4; if (!(PS >= 128 && PS <= 1048576)) throw new Error('the page size in the file is not valid'); if (xmlAt + xmlLen > file.size) throw new Error('the file is cut short. Copy it again from the source');
  const toLog = p => Math.floor(p / PS) * PL + p % PS;
  const read = async (lo, len) => { const p0 = Math.floor(lo / PL), p1 = Math.floor((lo + len - 1) / PL), raw = new Uint8Array(await file.slice(p0 * PS, (p1 + 1) * PS).arrayBuffer()), out = new Uint8Array((p1 - p0 + 1) * PL); let n = 0; for (let q = 0; q < raw.length; q += PS) { const c = raw.subarray(q, Math.min(q + PL, raw.length)); out.set(c, n); n += c.length; } return out.subarray(lo - p0 * PL, Math.min(n, lo - p0 * PL + len)); };
  const X = new DOMParser().parseFromString(new TextDecoder().decode(await read(toLog(xmlAt), xmlLen)).replace(/\0+$/, ''), 'application/xml'); if (X.querySelector('parsererror')) throw new Error('the index inside the file is damaged');
  const kid = (n, t) => n ? [...n.children].find(c => c.nodeName === t) : null, num = (n, d) => { const v = n && n.textContent.trim() !== '' ? +n.textContent : n ? 0 : d; return isNaN(v) ? d : v; }, attr = (n, a, d) => n.hasAttribute(a) ? +n.getAttribute(a) : d;
  const d3 = kid(X.documentElement, 'data3D'), scans = [...(d3 ? d3.children : [])].map((s, i) => { const pts = kid(s, 'points'); if (!pts || pts.getAttribute('type') !== 'CompressedVector') return null; const proto = kid(pts, 'prototype'), leaves = []; (function walk(n) { [...n.children].forEach(c => c.getAttribute('type') === 'Structure' ? walk(c) : leaves.push(c)); })(proto);
    const fields = leaves.map(c => { const t = c.getAttribute('type'), f = { name: c.nodeName.replace(/^.*:/, ''), t }; if (t === 'Float') f.bits = c.getAttribute('precision') === 'single' ? 32 : 64; else if (t === 'Integer' || t === 'ScaledInteger') { const lo = BigInt(c.getAttribute('minimum') || '-9223372036854775808'), hi = BigInt(c.getAttribute('maximum') || '9223372036854775807'); f.min = Number(lo); f.max = Number(hi); f.bits = hi > lo ? (hi - lo).toString(2).length : 0; f.scale = t === 'ScaledInteger' ? attr(c, 'scale', 1) : 1; f.off = t === 'ScaledInteger' ? attr(c, 'offset', 0) : 0; } else f.t = 'String'; return f; });
    const ps = kid(s, 'pose'), q = kid(ps, 'rotation'), tr = kid(ps, 'translation'), cl = kid(s, 'colorLimits'), il = kid(s, 'intensityLimits');
    return { name: (kid(s, 'name') || {}).textContent || `${name} scan ${i + 1}`, n: +pts.getAttribute('recordCount') || 0, at: +pts.getAttribute('fileOffset'), fields, q: q ? ['w', 'x', 'y', 'z'].map((k, j) => num(kid(q, k), j ? 0 : 1)) : [1, 0, 0, 0], tr: tr ? ['x', 'y', 'z'].map(k => num(kid(tr, k), 0)) : [0, 0, 0], cl: cl && ['Red', 'Green', 'Blue'].map(k => [num(kid(cl, 'color' + k + 'Minimum'), 0), num(kid(cl, 'color' + k + 'Maximum'), 255)]), il: il && [num(kid(il, 'intensityMinimum'), 0), num(kid(il, 'intensityMaximum'), 1)] }; }).filter(s => s && s.n > 0);
  if (!scans.length) throw new Error('the file holds no scan points'); const total = scans.reduce((a, s) => a + s.n, 0), stride = Math.max(1, Math.ceil(total / CLOUD_LIMIT)), done = []; let seen = 0, tick = performance.now();
  log(`${name}: ${scans.length} scan${scans.length > 1 ? 's' : ''}, ${total.toLocaleString()} points.`);
  for (const s of scans) {
    const F = s.fields, ix = n => F.findIndex(f => f.name === n), iC = ['cartesianX', 'cartesianY', 'cartesianZ'].map(ix), iS = ['sphericalRange', 'sphericalAzimuth', 'sphericalElevation'].map(ix), sph = iC.some(i => i < 0); if (sph && iS.some(i => i < 0)) { log(`${s.name}: this scan has no point positions, so it was skipped.`, true); continue; }
    if (F.some(f => f.t === 'String')) { log(`${s.name}: this scan stores text with its points, which cannot be read, so it was skipped.`, true); continue; }
    const iB = ix(sph ? 'sphericalInvalidState' : 'cartesianInvalidState'), iR = ['colorRed', 'colorGreen', 'colorBlue'].map(ix), hasC = iR.every(i => i >= 0), iI = ix('intensity'), use = new Set([...(sph ? iS : iC), iB, ...(hasC ? iR : [iI])]), cap = Math.ceil(s.n / stride), P = new Float64Array(cap * 3), C = hasC || iI >= 0 ? new Float32Array(cap * (hasC ? 3 : 1)) : null;
    const [qw, qx, qy, qz] = (() => { const L = Math.hypot(...s.q) || 1; return s.q.map(v => v / L); })(), Rm = [1 - 2 * (qy * qy + qz * qz), 2 * (qx * qy - qz * qw), 2 * (qx * qz + qy * qw), 2 * (qx * qy + qz * qw), 1 - 2 * (qx * qx + qz * qz), 2 * (qy * qz - qx * qw), 2 * (qx * qz - qy * qw), 2 * (qy * qz + qx * qw), 1 - 2 * (qx * qx + qy * qy)];
    const hd = await read(toLog(s.at), 32), hv = new DataView(hd.buffer, hd.byteOffset, 32); if (hd[0] !== 1) throw new Error('the point data in the file is damaged'); const start = toLog(s.at), end = start + u64(hv, 8); let pos = toLog(u64(hv, 16));
    // each field is one long run of bits spread over the packets; keep what has not been used yet
    const Q = F.map(() => ({ b: new Uint8Array(0), bit: 0 })); let rec = 0, kept = 0, buf = new Uint8Array(0), bufAt = 0; const val = F.map(() => 0);
    const need = async (at, len) => { if (at < bufAt || at + len > bufAt + buf.length) { buf = await read(at, Math.min(Math.max(len, 4194304), Math.max(len, end - at))); bufAt = at; } return buf.subarray(at - bufAt, at - bufAt + len); };
    while (pos < end && rec < s.n) {
      const h = await need(pos, 4), type = h[0], len = (h[2] | h[3] << 8) + 1; if (type !== 1) { if (type > 2) throw new Error('the point data in the file is damaged'); pos += len; continue; }
      const pk = await need(pos, len), nb = pk[4] | pk[5] << 8; let o = 6 + nb * 2; if (nb !== F.length || pk.length < o) throw new Error('the point data in the file is damaged');
      for (let k = 0; k < nb; k++) { const L = pk[6 + k * 2] | pk[7 + k * 2] << 8, q = Q[k], old = q.b.subarray(q.bit >> 3); if (L) { const j = new Uint8Array(old.length + L); j.set(old); j.set(pk.subarray(o, o + L), old.length); q.b = j; q.bit &= 7; q.dv = new DataView(j.buffer); } o += L; } pos += len;
      let m = s.n - rec; F.forEach((f, k) => { if (f.bits) m = Math.min(m, Math.floor((Q[k].b.length * 8 - Q[k].bit) / f.bits)); });
      for (let i = 0; i < m; i++, rec++) { const take = rec % stride === 0;
        if (!take) continue;
        for (const k of use) { if (k < 0) continue; const f = F[k], q = Q[k]; if (!f.bits) { val[k] = f.t === 'Float' ? 0 : f.min * f.scale + f.off; continue; } const at = q.bit + i * f.bits;
          if (f.t === 'Float') { val[k] = f.bits === 32 ? q.dv.getFloat32(at >> 3, true) : q.dv.getFloat64(at >> 3, true); continue; }
          let v = 0, got = 0, by = Math.floor(at / 8), sh = at & 7; while (got < f.bits) { const n = Math.min(8 - sh, f.bits - got); v += ((q.b[by] >> sh) & ((1 << n) - 1)) * Math.pow(2, got); got += n; sh = 0; by++; } val[k] = (v + f.min) * f.scale + f.off; }
        if (iB >= 0 && val[iB] !== 0) continue; let x, y, z; if (sph) { const r = val[iS[0]], az = val[iS[1]], el = val[iS[2]]; x = r * Math.cos(el) * Math.cos(az); y = r * Math.cos(el) * Math.sin(az); z = r * Math.sin(el); } else { x = val[iC[0]]; y = val[iC[1]]; z = val[iC[2]]; } if (!isFinite(x + y + z)) continue;
        P[kept * 3] = Rm[0] * x + Rm[1] * y + Rm[2] * z + s.tr[0]; P[kept * 3 + 1] = Rm[3] * x + Rm[4] * y + Rm[5] * z + s.tr[1]; P[kept * 3 + 2] = Rm[6] * x + Rm[7] * y + Rm[8] * z + s.tr[2]; if (hasC) for (let k = 0; k < 3; k++) C[kept * 3 + k] = val[iR[k]]; else if (C) C[kept] = val[iI]; kept++; }
      F.forEach((f, k) => { Q[k].bit += m * f.bits; }); if (performance.now() - tick > 200) { $('#prompt').textContent = `Reading ${name}: ${Math.round((seen + rec) / total * 100)}%`; await new Promise(r => setTimeout(r, 0)); tick = performance.now(); }
    }
    seen += s.n; if (rec < s.n) log(`${s.name}: the file ends early. ${rec.toLocaleString()} of ${s.n.toLocaleString()} points were there.`, true); if (kept) done.push({ s, P: P.subarray(0, kept * 3), C, kept, hasC });
  }
  if (!done.length) throw new Error('no usable points were found'); const mn = [Infinity, Infinity, Infinity]; done.forEach(d => { for (let i = 0; i < d.P.length; i++) if (d.P[i] < mn[i % 3]) mn[i % 3] = d.P[i]; });
  const objs = done.map(d => { const f = new Float32Array(d.P.length); for (let i = 0; i < f.length; i++) f[i] = (d.P[i] - mn[i % 3]) * 39.37007874; let c = null; if (d.C) { c = new Float32Array(d.kept * 3); const lim = d.hasC ? d.s.cl || [[0, 255], [0, 255], [0, 255]] : null; let a = Infinity, b = -Infinity; if (!d.hasC) { if (d.s.il && d.s.il[1] > d.s.il[0]) [a, b] = d.s.il; else for (let i = 0; i < d.kept; i++) { if (d.C[i] < a) a = d.C[i]; if (d.C[i] > b) b = d.C[i]; } }
      for (let i = 0; i < d.kept; i++) for (let k = 0; k < 3; k++) { const [l, h] = lim ? lim[k] : [a, b]; c[i * 3 + k] = Math.max(0, Math.min(1, (d.C[d.hasC ? i * 3 + k : i] - l) / ((h - l) || 1))); } } return makeCloud(f, c, d.s.name); });
  showPrompt(); log(`${name}: E57 scans are in meters, so the size was converted to inches. Moved so the lowest corner sits at 0,0,0 (it was at ${mn.map(x => x.toFixed(2)).join(', ')} m).` + (stride > 1 ? ` Every ${stride}th point was kept to stay under 3 million.` : '')); return { objs, scale: 1 };
}
async function parseLAS(file, name) { const buf = await file.slice(0, 400).arrayBuffer(), dv = new DataView(buf); if (buf.byteLength < 230 || String.fromCharCode(dv.getUint8(0), dv.getUint8(1), dv.getUint8(2), dv.getUint8(3)) !== 'LASF') throw new Error('this is not a LAS file');
  const minor = dv.getUint8(25), off = dv.getUint32(96, true), fmtId = dv.getUint8(104) & 63, rec = dv.getUint16(105, true); let n = dv.getUint32(107, true); if (minor >= 4 && dv.getUint16(94, true) >= 375) { const big = Number(dv.getBigUint64(247, true)); if (big > 0) n = big; } if (dv.getUint8(104) & 128) throw new Error('this LAS file is compressed (LAZ), which cannot be read yet');
  const sc = [131, 139, 147].map(o => dv.getFloat64(o, true)), of = [155, 163, 171].map(o => dv.getFloat64(o, true)), rgb = ({ 2: 20, 3: 28, 5: 28, 7: 30, 8: 30, 10: 30 })[fmtId]; n = Math.min(n, Math.floor((file.size - off) / rec)); if (!(n > 0) || rec < 12) throw new Error('the file holds no points');
  const u = await askScanUnits(name, n.toLocaleString(), 'Meters');
  const stride = Math.max(1, Math.ceil(n / 3e6)), cnt = Math.ceil(n / stride), pos = new Float32Array(cnt * 3), col = rgb !== undefined && rgb + 6 <= rec ? new Float32Array(cnt * 3) : null; let mn = [Infinity, Infinity, Infinity], maxc = 0; const raw = new Float64Array(cnt * 3);
  const step = Math.floor(33554432 / rec / stride) * stride || stride; let j = 0; for (let g = 0; g < n; g += step) { const dv = new DataView(await file.slice(off + g * rec, off + Math.min(n, g + step) * rec).arrayBuffer()), m = Math.min(step, n - g); for (let i = 0; i < m; i += stride, j++) { const p = i * rec; for (let k = 0; k < 3; k++) { const val = dv.getInt32(p + k * 4, true) * sc[k] + of[k]; raw[j * 3 + k] = val; if (val < mn[k]) mn[k] = val; } if (col) for (let k = 0; k < 3; k++) { const c = dv.getUint16(p + rgb + k * 2, true); col[j * 3 + k] = c; if (c > maxc) maxc = c; } } promptEl.textContent = `Reading ${name}: ${Math.round((g + m) / n * 100)}%`; await new Promise(r => setTimeout(r, 0)); } showPrompt();
  for (let i = 0; i < raw.length; i++) pos[i] = (raw[i] - mn[i % 3]) * u; if (col) { const d = maxc > 255 ? 65535 : 255; for (let i = 0; i < col.length; i++) col[i] /= d; }
  log(`${name}: moved so its lowest corner sits at 0,0,0 (it was at ${mn.map(x => x.toFixed(2)).join(', ')} in the scan's own units).` + (stride > 1 ? ` Every ${stride}th point was kept to stay under 3 million.` : '')); return { objs: [makeCloud(pos, col && maxc > 0 ? col : null, name)], scale: 1 }; }

/* ---------- more annotation: angle, radius, diameter, leader, hatch, styles ---------- */
const dimStyle = () => curSt || curStyle();
function dimEnd(p, din, e, h, tk) { const s = dimStyle().arrow; if (s === 'Arrow') return [{ pts: [p.clone().addScaledVector(din, h * 0.6).addScaledVector(e, h * 0.17), p, p.clone().addScaledVector(din, h * 0.6).addScaledVector(e, -h * 0.17)] }]; if (s === 'Dot') { const r = h * 0.14; return [{ pts: [p.clone().addScaledVector(din, r), p.clone().addScaledVector(e, r), p.clone().addScaledVector(din, -r), p.clone().addScaledVector(e, -r)], closed: true }]; } return [{ pts: [p.clone().sub(tk), p.clone().add(tk)] }]; }
function dimKind(o) { const n = T(o.n).normalize(), h = doc.dimH, x0 = Math.abs(n.z) > 0.9 ? V(1, 0, 0) : V(0, 0, 1).cross(n).normalize(), y0 = n.clone().cross(x0), lines = []; let text = '', mid = T(o.off), x = x0, y = y0, len = 0;
  const arrow = (p, din) => { const e = n.clone().cross(din); lines.push({ pts: [p.clone().addScaledVector(din, h * 0.6).addScaledVector(e, h * 0.17), p, p.clone().addScaledVector(din, h * 0.6).addScaledVector(e, -h * 0.17)] }); };
  if (o.kind === 'angle') { const c = T(o.c), u1 = T(o.a).sub(c), u2 = T(o.b).sub(c), l1 = u1.length(), l2 = u2.length(); u1.normalize(); u2.normalize(); const r = Math.max(T(o.off).distanceTo(c), 1e-6), th = Math.acos(Math.max(-1, Math.min(1, u1.dot(u2)))), N = 24, arc = [];
    if (th > 1e-6 && th < Math.PI - 1e-6) { for (let k = 0; k <= N; k++) { const s = k / N; arc.push(c.clone().addScaledVector(u1, r * Math.sin((1 - s) * th) / Math.sin(th)).addScaledVector(u2, r * Math.sin(s * th) / Math.sin(th))); } lines.push({ pts: arc }); arrow(arc[0], arc[1].clone().sub(arc[0]).normalize()); arrow(arc[N], arc[N - 1].clone().sub(arc[N]).normalize()); }
    if (r > l1) lines.push({ pts: [T(o.a), c.clone().addScaledVector(u1, r + h * 0.4)] }); if (r > l2) lines.push({ pts: [T(o.b), c.clone().addScaledVector(u2, r + h * 0.4)] });
    const bis = u1.clone().add(u2); if (bis.lengthSq() < 1e-9) bis.copy(y0); bis.normalize(); mid = c.clone().addScaledVector(bis, r + h * 0.9); len = th * 180 / Math.PI; text = (Math.round(len * 10) / 10) + '°'; }
  else if (o.kind === 'radius' || o.kind === 'diameter') { const c = T(o.c), a = T(o.a), u = a.clone().sub(c), r = u.length(); u.normalize(); const off = T(o.off), dia = o.kind === 'diameter', from = dia ? c.clone().addScaledVector(u, -r) : c.clone(), out = off.clone().sub(c).dot(u) > r;
    lines.push({ pts: [from, out ? off : a] }); arrow(a, out ? u.clone() : u.clone().negate()); if (dia) arrow(from, u.clone()); len = dia ? 2 * r : r; text = (dia ? 'Ø' : 'R') + fmt(len); mid = off.clone().addScaledVector(y0, h * 0.75); }
  else if (o.kind === 'leader') { const pts = o.pts.map(T); lines.push({ pts }); if (pts.length > 1) arrow(pts[0], pts[1].clone().sub(pts[0]).normalize()); x = T(o.d).normalize(); y = n.clone().cross(x); text = o.s || ''; mid = pts[pts.length - 1].clone().addScaledVector(x, text.length * h * 0.3 + h * 0.5); }
  else if (o.kind === 'hatch') { const pts = o.pts.map(T), bx = T(o.d).normalize(), by = n.clone().cross(bx); mid = pts[0]; let count = 0;
    (o.pat || [45]).forEach(deg => { const an = deg * Math.PI / 180, dir = bx.clone().multiplyScalar(Math.cos(an)).addScaledVector(by, Math.sin(an)), nr = bx.clone().multiplyScalar(-Math.sin(an)).addScaledVector(by, Math.cos(an)), ts = pts.map(p => p.dot(nr)), lo = Math.min(...ts), hi = Math.max(...ts), g = Math.max(o.gap || 0.25, (hi - lo) / 1500);
      for (let t = Math.ceil(lo / g) * g + 1e-7; t < hi && count < 6000; t += g) { const xs = []; for (let i = 0; i < pts.length; i++) { const j = (i + 1) % pts.length; if ((ts[i] <= t) !== (ts[j] <= t)) xs.push(pts[i].clone().lerp(pts[j], (t - ts[i]) / (ts[j] - ts[i]))); } xs.sort((p, q) => p.dot(dir) - q.dot(dir)); for (let i = 0; i + 1 < xs.length; i += 2) { lines.push({ pts: [xs[i], xs[i + 1]] }); count++; } } }); }
  return { lines, len, text, mid, x, y, n }; }
const annoAdd = o => { ensureLayer('Dimensions', '#8a2be2'); o.layer = 'Dimensions'; return addObj(o); };
def('DimAngle', async () => { const cp = cpx(), c = await needPoint('Corner (vertex) of the angle'), a = await needPoint('Point on the first side', { base: c, preview: p => [[c, p]] }), b = await needPoint('Point on the second side', { base: c, preview: p => [[c, a], [c, p]] }); const mk = off => ({ type: 'dim', kind: 'angle', c: A(c), a: A(a), b: A(b), off: A(off), d: A(cp.x), n: A(cp.n) });
  const off = await needPoint('Dimension arc location', { preview: p => dimGeom(mk(p)).lines.map(l => ({ pts: l.pts })) }); const o = annoAdd(mk(off)); log('Angle: ' + dimGeom(o).text); }, ['dimangle']);
async function dimCircle(kind) { const id = (await getObjects('Select a circle or arc', o => o.type === 'circle' || o.type === 'arc'))[0], s = byId(id), c = T(s.c), r = T(s.u).length(), n = T(s.u).cross(T(s.v)).normalize(), onC = p => { const w = p.clone().sub(c); w.addScaledVector(n, -w.dot(n)); return w.lengthSq() < 1e-12 ? c.clone().add(T(s.u)) : c.clone().addScaledVector(w.normalize(), r); };
  const mk = off => ({ type: 'dim', kind, c: A(c), a: A(onC(off)), b: A(onC(off)), off: A(off), d: A(T(s.u).normalize()), n: A(n) }); setSel([]); const off = await needPoint('Dimension location', { preview: p => dimGeom(mk(p)).lines.map(l => ({ pts: l.pts })) }); const o = annoAdd(mk(off)); log((kind === 'diameter' ? 'Diameter: ' : 'Radius: ') + fmt(dimGeom(o).len)); }
def('DimRadius', () => dimCircle('radius'), ['dimradius']); def('DimDiameter', () => dimCircle('diameter'), ['dimdiameter']);
def('Leader', async () => { const cp = cpx(), pts = [await needPoint('Arrow point of the leader')]; for (;;) { const r = await getPoint(pts.length < 2 ? 'Next point of the leader' : 'Next point (Enter when done)', { base: pts[pts.length - 1], preview: p => [{ pts: pts.concat([p]) }], enter: pts.length > 1 }); if (!r.pt) break; pts.push(r.pt); if (pts.length > 8) break; }
  if (pts.length < 2) throw new Cancel(); const r = await ask({ kind: 'string', prompt: 'Leader text' }); if (!r.str) throw new Cancel(); annoAdd({ type: 'dim', kind: 'leader', pts: pts.map(A), s: r.str, a: A(pts[0]), b: A(pts[0]), off: A(pts[0]), d: A(cp.x), n: A(cp.n) }); });
def('Hatch', async () => { const ids = await getObjects('Select closed curves to hatch, then Done', o => isCurve(o) && crvClosed(o)), cp = cpx(); const r = await ask({ kind: 'option', prompt: 'Hatch pattern', options: ['Lines45', 'Lines135', 'Cross', 'Horizontal', 'Vertical'], enter: true }); const pat = ({ Lines45: [45], Lines135: [135], Cross: [45, 135], Horizontal: [0], Vertical: [90] })[r.opt || 'Lines45'];
  const gap = await getNumber('Line spacing', st.lastHatch || 0.25); if (!(gap > 0)) throw new Cancel(); st.lastHatch = gap; const out = ids.map(id => { const pts = curvePts(byId(id)); let n = newell(pts).normalize(); if (n.dot(cp.n) < 0) n.negate(); const bx = Math.abs(n.dot(cp.n)) > 0.99 ? cp.x.clone() : (Math.abs(n.z) > 0.9 ? V(1, 0, 0) : V(0, 0, 1).cross(n).normalize()); return annoAdd({ type: 'dim', kind: 'hatch', pts: pts.map(A), pat, gap, a: A(pts[0]), b: A(pts[0]), off: A(pts[0]), d: A(bx), n: A(n) }).id; }); setSel(out); log(`Hatched ${out.length} shape${out.length > 1 ? 's' : ''}.`); });
def('DimStyle', async () => { const s = dimStyle(), r = await ask({ kind: 'option', prompt: `Dimension arrows <${s.arrow}>`, options: ['Tick', 'Arrow', 'Dot'], enter: true }); if (r.opt) s.arrow = r.opt; const h = await getNumber('Dimension text height', doc.dimH); if (h > 0) setDimH(h); tcache.clear(); rebuildAll(); dirty = true; log(`Dimension style: ${s.arrow} ends, text ${fmt(doc.dimH)} high.`); }, ['dimensionstyle']);
/* ---------- parallel projection, Project snap, right-click and long-press menus ---------- */
def('Projection', async () => { const v = av; if (v.ortho) return log('This viewport is a flat view. Switch it to Perspective first.'); v.par = !v.par; draw(); log(v.par ? 'Parallel projection: lines stay parallel, like an isometric drawing.' : 'Perspective projection.'); }, ['parallel']); CMD.projection.quiet = true;
def('Project', async () => { st.project = !st.project; syncStatus(); log(st.project ? 'Project is on: object snaps land on the construction plane.' : 'Project is off.'); }); CMD.project.quiet = true;
function ctxMenu(v, x, y) { const id = pickObject(v, x, y, 8); if (id && !sel.has(id)) setSel([id]); const R = v.el.getBoundingClientRect(), cx = R.left + x, cy = R.top + y;
  popup({ getBoundingClientRect: () => ({ left: cx, right: cx, top: cy, bottom: cy }) }, (add, sep) => { const items = sel.size ? [['Move', 'Move'], ['Copy', 'Copy'], ['Rotate', 'Rotate'], ['Mirror', 'Mirror'], ['Scale', 'Scale'], ['Edit points', 'PointsOn'], ['Change layer', 'ChangeLayer'], ['Hide', 'Hide'], ['Lock', 'Lock'], ['Zoom to selection', 'ZoomSelected'], ['Properties', 'Properties'], ['Delete', 'Delete']] : [['Select all', 'SelAll'], ['Show hidden objects', 'Show'], ['Unlock all', 'Unlock'], ['Zoom extents', 'ZoomExtents'], ['Undo', 'Undo'], ['Redo', 'Redo'], ['Options', 'Options']];
    sep(sel.size ? sel.size + ' selected' : 'Drawing'); items.forEach(([t, c]) => add(t, () => run(c))); }); }
/* ---------- files: zip wrapper, Rhino .3dm, STEP ---------- */
const CRC = (() => { const t = new Uint32Array(256); for (let n = 0; n < 256; n++) { let c = n; for (let k = 0; k < 8; k++) c = c & 1 ? 0xEDB88320 ^ (c >>> 1) : c >>> 1; t[n] = c >>> 0; } return b => { let c = 0xFFFFFFFF; for (let i = 0; i < b.length; i++) c = t[(c ^ b[i]) & 255] ^ (c >>> 8); return (c ^ 0xFFFFFFFF) >>> 0; }; })();
function zipOne(name, bytes) { const nm = new TextEncoder().encode(name), crc = CRC(bytes), n = bytes.length, out = new Uint8Array(30 + nm.length + n + 46 + nm.length + 22), dv = new DataView(out.buffer); let o = 0;
  dv.setUint32(0, 0x04034b50, true); dv.setUint16(4, 20, true); dv.setUint16(12, 0x21, true); dv.setUint32(14, crc, true); dv.setUint32(18, n, true); dv.setUint32(22, n, true); dv.setUint16(26, nm.length, true); out.set(nm, 30); out.set(bytes, 30 + nm.length); o = 30 + nm.length + n; const cd = o;
  dv.setUint32(o, 0x02014b50, true); dv.setUint16(o + 4, 20, true); dv.setUint16(o + 6, 20, true); dv.setUint16(o + 14, 0x21, true); dv.setUint32(o + 16, crc, true); dv.setUint32(o + 20, n, true); dv.setUint32(o + 24, n, true); dv.setUint16(o + 28, nm.length, true); out.set(nm, o + 46); o += 46 + nm.length; const len = o - cd;
  dv.setUint32(o, 0x06054b50, true); dv.setUint16(o + 8, 1, true); dv.setUint16(o + 10, 1, true); dv.setUint32(o + 12, len, true); dv.setUint32(o + 16, cd, true); return out; }
async function saveBin(filename, data, msg) { if (!dl) return log('Saving files is not available in this view. Open the page in Claude to save.', true); try { await dl.save({ filename, data }); log(msg); } catch (e) { log(e && e.code === 'declined' ? 'Save cancelled.' : 'The file could not be saved here' + (e && e.code ? ' (' + e.code + ').' : '.'), true); } }
async function make3dm() { const r = await ensureRhino(), f = new r.File3dm(); try { f.settings().modelUnitSystem = r.UnitSystem.Inches; } catch (e) {} const li = {}; let n = 0, skipped = 0;
  doc.layers.forEach(l => { const L = new r.Layer(); L.name = l.name; const c = new THREE.Color(l.color || '#000000'); L.color = { r: Math.round(c.r * 255), g: Math.round(c.g * 255), b: Math.round(c.b * 255), a: 255 }; li[l.name] = f.layers().add(L); });
  const P = v => [v.x, v.y, v.z], add = (g, o, nm) => { const a = new r.ObjectAttributes(); a.layerIndex = li[o.layer] || 0; if (nm || o.name) a.name = nm || o.name; f.objects().add(g, a); n++; };
  const plc = (pts, closed) => { const pl = new r.Polyline(); pts.forEach(p => pl.add(p.x, p.y, p.z)); if (closed) pl.add(pts[0].x, pts[0].y, pts[0].z); return pl.toPolylineCurve(); };
  const meshOf = F => { const m = new r.Mesh(), map = new Map(), idx = i => { const k = Math.round(F[i] * 1e5) + ',' + Math.round(F[i + 1] * 1e5) + ',' + Math.round(F[i + 2] * 1e5); let j = map.get(k); if (j === undefined) { j = map.size; map.set(k, j); m.vertices().add(F[i], F[i + 1], F[i + 2]); } return j; }; for (let i = 0; i < F.length; i += 9) m.faces().addTriFace(idx(i), idx(i + 3), idx(i + 6)); m.normals().computeNormals(); return m; };
  for (const o of doc.objects) { try {
    if (o.type === 'point') add(new r.Point(o.p), o);
    else if (o.type === 'polyline') add(plc(o.pts.map(T), o.closed), o);
    else if (o.type === 'circle' || o.type === 'arc') { const u = T(o.u), v = T(o.v), a0 = o.type === 'arc' ? o.a0 : 0, x = u.clone().multiplyScalar(Math.cos(a0)).addScaledVector(v, Math.sin(a0)).normalize(), y = u.clone().multiplyScalar(-Math.sin(a0)).addScaledVector(v, Math.cos(a0)).normalize(), c = new r.Circle(u.length()); c.plane = { origin: o.c, xAxis: P(x), yAxis: P(y), zAxis: P(x.clone().cross(y)) }; add(o.type === 'circle' ? c.toNurbsCurve() : r.ArcCurve.createFromArc(new r.Arc(c, o.a1 - o.a0)), o); }
    else if (o.type === 'spline') { if (o.interp || o.pts.length < 2) add(plc(tess(o).L[0].pts, false), o); else { const l = new r.Point3dList(); o.pts.forEach(p => l.add(p[0], p[1], p[2])); add(r.NurbsCurve.create(false, Math.min(o.deg || 3, o.pts.length - 1), l), o); } }
    else if (o.type === 'extrusion') { let g = null; const pts = o.pts.map(T), d = T(o.dir), h = d.length(), nn = newell(pts).normalize(); if (!o.smooth && h > 1e-9 && Math.abs(Math.abs(nn.dot(d) / h) - 1) < 1e-6) { const bw = new THREE.Box3().setFromPoints(pts.concat(pts.map(q => q.clone().add(d)))).getCenter(V()); for (const s of [h, -h]) { const e = r.Extrusion.create(plc(pts, true), s, true); if (!e) continue; const bb = e.getBoundingBox(); if (Math.hypot((bb.min[0] + bb.max[0]) / 2 - bw.x, (bb.min[1] + bb.max[1]) / 2 - bw.y, (bb.min[2] + bb.max[2]) / 2 - bw.z) < 1e-4) { g = e; break; } } } add(g || meshOf(extrusionTris(o)), o, o.name || 'Solid'); }
    else if (o.type === 'mesh') add(meshOf(meshWorld(o)), o);
    else if (o.type === 'cloud') { const F = meshWorld(o), pc = new r.PointCloud(); for (let i = 0; i < F.length; i += 3) pc.add([F[i], F[i + 1], F[i + 2]]); add(pc, o); }
    else if (o.type === 'dim') { const G = dimGeom(o); G.lines.forEach(l => add(plc(l.pts, !!l.closed), o)); if (G.text) add(new r.TextDot(G.text, P(G.mid)), o); }
    else if (o.type === 'text') add(new r.TextDot(o.s, o.p), o);
  } catch (e) { skipped++; } }
  return { bytes: new Uint8Array(f.toByteArray()), n, skipped }; }
function toSTEP() { const solids = doc.objects.filter(o => isSolid(o) && shown(o) && isWatertight(solidTris(o))); if (!solids.length) return null; const L = [], add = s => { L.push(s); return '#' + L.length; }, S = 25.4;
  const num = x => { let s = (Math.abs(x) < 5e-7 ? 0 : x).toFixed(6).replace(/0+$/, ''); return s; }, pt = p => add(`CARTESIAN_POINT('',(${num(p[0] * S)},${num(p[1] * S)},${num(p[2] * S)}))`), dir = d => add(`DIRECTION('',(${num(d.x)},${num(d.y)},${num(d.z)}))`), q = s => String(s || '').replace(/[^\x20-\x7e]/g, '_').replace(/'/g, "''");
  const ac = add("APPLICATION_CONTEXT('core data for automotive mechanical design processes')"); add(`APPLICATION_PROTOCOL_DEFINITION('international standard','automotive_design',2000,${ac})`); const pc = add(`PRODUCT_CONTEXT('',${ac},'mechanical')`), pdc = add(`PRODUCT_DEFINITION_CONTEXT('part definition',${ac},'design')`);
  const lu = add('(LENGTH_UNIT()NAMED_UNIT(*)SI_UNIT(.MILLI.,.METRE.))'), au = add('(NAMED_UNIT(*)PLANE_ANGLE_UNIT()SI_UNIT($,.RADIAN.))'), su = add('(NAMED_UNIT(*)SI_UNIT($,.STERADIAN.)SOLID_ANGLE_UNIT())'), unc = add(`UNCERTAINTY_MEASURE_WITH_UNIT(LENGTH_MEASURE(0.001),${lu},'distance_accuracy_value','')`);
  const ctx = add(`(GEOMETRIC_REPRESENTATION_CONTEXT(3)GLOBAL_UNCERTAINTY_ASSIGNED_CONTEXT((${unc}))GLOBAL_UNIT_ASSIGNED_CONTEXT((${lu},${au},${su}))REPRESENTATION_CONTEXT('',''))`), o0 = pt([0, 0, 0]), zd = dir(V(0, 0, 1)), xd = dir(V(1, 0, 0)), ax0 = add(`AXIS2_PLACEMENT_3D('',${o0},${zd},${xd})`);
  solids.forEach((o, si) => { const P = solidTris(o), vmap = new Map(), verts = [], tris = [], vi = i => { const k = Math.round(P[i] * 1e4) + ',' + Math.round(P[i + 1] * 1e4) + ',' + Math.round(P[i + 2] * 1e4); let j = vmap.get(k); if (j === undefined) { j = verts.length; vmap.set(k, j); verts.push([P[i], P[i + 1], P[i + 2]]); } return j; };
    for (let i = 0; i < P.length; i += 9) { const t = [vi(i), vi(i + 3), vi(i + 6)]; if (t[0] !== t[1] && t[1] !== t[2] && t[0] !== t[2]) tris.push(t); } const vv = i => V(...verts[i]);
    const tn = tris.map(t => vv(t[1]).sub(vv(t[0])).cross(vv(t[2]).sub(vv(t[0]))).normalize()), pk = tris.map((t, i) => [tn[i].x, tn[i].y, tn[i].z].map(x => Math.round(x * 2000)).join(',') + ',' + Math.round(tn[i].dot(vv(t[0])) * 500));
    const emap = new Map(); tris.forEach((t, i) => { for (let j = 0; j < 3; j++) emap.set(t[j] + '>' + t[(j + 1) % 3], i); }); const comp = new Int32Array(tris.length).fill(-1); let nc = 0;
    for (let i = 0; i < tris.length; i++) { if (comp[i] >= 0) continue; const st2 = [i]; comp[i] = nc; while (st2.length) { const a = st2.pop(), t = tris[a]; for (let j = 0; j < 3; j++) { const b = emap.get(t[(j + 1) % 3] + '>' + t[j]); if (b !== undefined && comp[b] < 0 && pk[b] === pk[a]) { comp[b] = nc; st2.push(b); } } } nc++; }
    const vp = new Map(), vpt = i => { let r = vp.get(i); if (!r) vp.set(i, r = add(`VERTEX_POINT('',${pt(verts[i])})`)); return r; }, ec = new Map(), edge = (a, b) => { const k = a < b ? a + '|' + b : b + '|' + a; let e = ec.get(k); if (!e) { const d = vv(b).sub(vv(a)), len = d.length() * S; e = { id: add(`EDGE_CURVE('',${vpt(a)},${vpt(b)},${add(`LINE('',${pt(verts[a])},${add(`VECTOR('',${dir(d.normalize())},${num(len)})`)})`)},.T.)`), a }; ec.set(k, e); } return add(`ORIENTED_EDGE('',*,*,${e.id},${e.a === a ? '.T.' : '.F.'})`); };
    const faces = []; for (let c = 0; c < nc; c++) { const next = new Map(); let n0 = null; tris.forEach((t, i) => { if (comp[i] !== c) return; n0 = n0 || tn[i]; for (let j = 0; j < 3; j++) { const a = t[j], b = t[(j + 1) % 3], r = emap.get(b + '>' + a); if (r === undefined || comp[r] !== c) { if (!next.has(a)) next.set(a, []); next.get(a).push(b); } } });
      const loops = []; while (next.size) { const s = next.keys().next().value, lp = [s]; let cur = s; for (let g = 0; g < 100000; g++) { const arr = next.get(cur); if (!arr) break; const b = arr.pop(); if (!arr.length) next.delete(cur); if (b === s) break; lp.push(b); cur = b; } if (lp.length > 2) loops.push(lp); }
      if (!loops.length) continue; const area = lp => { const s = V(); for (let i = 0; i < lp.length; i++) s.add(vv(lp[i]).cross(vv(lp[(i + 1) % lp.length]))); return s.dot(n0) / 2; }; loops.sort((a, b) => area(b) - area(a));
      const bound = (lp, outer) => add(`${outer ? 'FACE_OUTER_BOUND' : 'FACE_BOUND'}('',${add(`EDGE_LOOP('',(${lp.map((a, i) => edge(a, lp[(i + 1) % lp.length])).join(',')}))`)},.T.)`), ref = vv(loops[0][1]).sub(vv(loops[0][0])).normalize();
      const pos = loops.filter(l => area(l) > 0), neg = loops.filter(l => area(l) <= 0); pos.forEach((lp, k) => { const bs = [bound(lp, true)].concat(k === 0 ? neg.map(l => bound(l, false)) : []); faces.push(add(`ADVANCED_FACE('',(${bs.join(',')}),${add(`PLANE('',${add(`AXIS2_PLACEMENT_3D('',${pt(verts[lp[0]])},${dir(n0)},${dir(ref)})`)})`)},.T.)`)); }); }
    const nm = q(o.name || 'Solid ' + (si + 1)), brep = add(`MANIFOLD_SOLID_BREP('${nm}',${add(`CLOSED_SHELL('',(${faces.join(',')}))`)})`), prod = add(`PRODUCT('${nm}','${nm}','',(${pc}))`), pdf = add(`PRODUCT_DEFINITION_FORMATION('','',${prod})`), pd = add(`PRODUCT_DEFINITION('design','',${pdf},${pdc})`), pds = add(`PRODUCT_DEFINITION_SHAPE('','',${pd})`), rep = add(`ADVANCED_BREP_SHAPE_REPRESENTATION('',(${ax0},${brep}),${ctx})`);
    add(`SHAPE_DEFINITION_REPRESENTATION(${pds},${rep})`); add(`PRODUCT_RELATED_PRODUCT_CATEGORY('part','',(${prod}))`); });
  return { text: `ISO-10303-21;\nHEADER;\nFILE_DESCRIPTION(('Amario Millwork CAD model'),'2;1');\nFILE_NAME('millwork-model.step','${new Date().toISOString().slice(0, 19)}',(''),(''),'Amario Millwork CAD','Amario Millwork CAD','');\nFILE_SCHEMA(('AUTOMOTIVE_DESIGN { 1 0 10303 214 1 1 1 1 }'));\nENDSEC;\nDATA;\n` + L.map((s, i) => `#${i + 1}=${s};`).join('\n') + '\nENDSEC;\nEND-ISO-10303-21;\n', n: solids.length }; }
/* ---------- save and export: one list of file types for the browser's own save window, or for the dialog where there is none ---------- */
function zipMany(files) { const parts = [], cd = []; let off = 0; files.forEach(([name, data]) => { const nm = new TextEncoder().encode(name), b = typeof data === 'string' ? new TextEncoder().encode(data) : data, crc = CRC(b), H = new Uint8Array(30 + nm.length), d = new DataView(H.buffer), C = new Uint8Array(46 + nm.length), c = new DataView(C.buffer); d.setUint32(0, 0x04034b50, true); d.setUint16(4, 20, true); d.setUint16(12, 0x21, true); d.setUint32(14, crc, true); d.setUint32(18, b.length, true); d.setUint32(22, b.length, true); d.setUint16(26, nm.length, true); H.set(nm, 30);
    c.setUint32(0, 0x02014b50, true); c.setUint16(4, 20, true); c.setUint16(6, 20, true); c.setUint16(14, 0x21, true); c.setUint32(16, crc, true); c.setUint32(20, b.length, true); c.setUint32(24, b.length, true); c.setUint16(28, nm.length, true); c.setUint32(42, off, true); C.set(nm, 46); parts.push(H, b); cd.push(C); off += H.length + b.length; });
  const n = cd.reduce((a, c) => a + c.length, 0), E = new Uint8Array(22), e = new DataView(E.buffer); e.setUint32(0, 0x06054b50, true); e.setUint16(8, files.length, true); e.setUint16(10, files.length, true); e.setUint32(12, n, true); e.setUint32(16, off, true); const all = [...parts, ...cd, E], out = new Uint8Array(all.reduce((a, p) => a + p.length, 0)); let q = 0; all.forEach(p => { out.set(p, q); q += p.length; }); return out; }
// solids as shared vertices and triangles, for the mesh formats
function solidList() { const xe = s => String(s).replace(/[<>&"']/g, ''), seen = {}; return doc.objects.filter(o => isSolid(o)).map((o, i) => { const F = solidTris(o), m = new Map(), v = [], t = []; for (let k = 0; k < F.length; k += 3) { const key = Math.round(F[k] * 1e5) + ',' + Math.round(F[k + 1] * 1e5) + ',' + Math.round(F[k + 2] * 1e5); let j = m.get(key); if (j === undefined) { j = v.length / 3; m.set(key, j); v.push(F[k], F[k + 1], F[k + 2]); } t.push(j); } const T2 = []; for (let k = 0; k < t.length; k += 3) if (t[k] !== t[k + 1] && t[k + 1] !== t[k + 2] && t[k] !== t[k + 2]) T2.push(t[k], t[k + 1], t[k + 2]);
    const g = o.group && doc.groups[o.group], base = xe((g && g.name ? g.name + ' ' : '') + (o.name || 'Solid ' + (i + 1))); seen[base] = (seen[base] || 0) + 1; return { name: seen[base] > 1 ? base + ' ' + seen[base] : base, layer: xe(o.layer), v, t: T2, c: new THREE.Color(o.color || layerOf(o).color || '#c9ccd0') }; }).filter(m => m.t.length); }
const cloudList = () => doc.objects.filter(o => o.type === 'cloud'), num = x => String(r6(x));
const needSolids = () => { const m = solidList(); if (!m.length) throw new Error('there are no solids in it. This file type only holds solids and meshes'); return m; };
function toSTL() { const M = needSolids(), n = M.reduce((a, m) => a + m.t.length / 3, 0), B = new ArrayBuffer(84 + n * 50), d = new DataView(B); d.setUint32(80, n, true); let q = 84; M.forEach(m => { for (let i = 0; i < m.t.length; i += 3) { const p = [0, 1, 2].map(k => V().fromArray(m.v, m.t[i + k] * 3)), nn = p[1].clone().sub(p[0]).cross(p[2].clone().sub(p[0])).normalize(); [nn, ...p].forEach(w => { d.setFloat32(q, w.x, true); d.setFloat32(q + 4, w.y, true); d.setFloat32(q + 8, w.z, true); q += 12; }); q += 2; } }); return new Uint8Array(B); }
function toOBJ() { const L = ['# Amario Millwork CAD, inches'], M = solidList(); let b = 1; M.forEach(m => { L.push('o ' + m.name.replace(/\s/g, '_'), 'g ' + m.layer.replace(/\s/g, '_')); for (let i = 0; i < m.v.length; i += 3) L.push(`v ${num(m.v[i])} ${num(m.v[i + 1])} ${num(m.v[i + 2])}`); for (let i = 0; i < m.t.length; i += 3) L.push(`f ${m.t[i] + b} ${m.t[i + 1] + b} ${m.t[i + 2] + b}`); b += m.v.length / 3; });
  doc.objects.filter(isCurve).forEach((o, k) => { tess(o).L.forEach(l => { L.push('o ' + (o.name || 'Curve_' + (k + 1)).replace(/\s/g, '_')); l.pts.forEach(p => L.push(`v ${num(p.x)} ${num(p.y)} ${num(p.z)}`)); L.push('l ' + l.pts.map((p, i) => b + i).join(' ') + (l.closed ? ' ' + b : '')); b += l.pts.length; }); }); if (b === 1) throw new Error('there are no solids or curves in it'); return L.join('\n') + '\n'; }
function toPLY() { const M = solidList(), C = cloudList(); if (!M.length && !C.length) throw new Error('there are no solids or point clouds in it'); const clouds = !M.length, nv = clouds ? C.reduce((a, o) => a + meshWorld(o).length / 3, 0) : M.reduce((a, m) => a + m.v.length / 3, 0), nf = clouds ? 0 : M.reduce((a, m) => a + m.t.length / 3, 0);
  const H = new TextEncoder().encode(`ply\nformat binary_little_endian 1.0\ncomment Amario Millwork CAD, inches\nelement vertex ${nv}\nproperty float x\nproperty float y\nproperty float z\nproperty uchar red\nproperty uchar green\nproperty uchar blue\n${nf ? `element face ${nf}\nproperty list uchar int vertex_indices\n` : ''}end_header\n`), B = new Uint8Array(H.length + nv * 15 + nf * 13), d = new DataView(B.buffer); B.set(H); let q = H.length, b = 0; const put = (x, y, z, r, g, bl) => { d.setFloat32(q, x, true); d.setFloat32(q + 4, y, true); d.setFloat32(q + 8, z, true); B[q + 12] = r * 255; B[q + 13] = g * 255; B[q + 14] = bl * 255; q += 15; };
  if (clouds) C.forEach(o => { const P = meshWorld(o), K = o.cdata && MESH.get(o.cdata), c = new THREE.Color(o.color || layerOf(o).color); for (let i = 0; i < P.length; i += 3) K && K.length === P.length ? put(P[i], P[i + 1], P[i + 2], K[i], K[i + 1], K[i + 2]) : put(P[i], P[i + 1], P[i + 2], c.r, c.g, c.b); });
  else { M.forEach(m => { for (let i = 0; i < m.v.length; i += 3) put(m.v[i], m.v[i + 1], m.v[i + 2], m.c.r, m.c.g, m.c.b); }); M.forEach(m => { for (let i = 0; i < m.t.length; i += 3) { B[q++] = 3; for (let k = 0; k < 3; k++) { d.setInt32(q, m.t[i + k] + b, true); q += 4; } } b += m.v.length / 3; }); } return B; }
function to3MF() { const M = needSolids(), hx = c => '#' + c.getHexString().toUpperCase() + 'FF'; return zipMany([['[Content_Types].xml', '<?xml version="1.0" encoding="UTF-8"?><Types xmlns="http://schemas.openxmlformats.org/package/2006/content-types"><Default Extension="rels" ContentType="application/vnd.openxmlformats-package.relationships+xml"/><Default Extension="model" ContentType="application/vnd.ms-package.3dmanufacturing-3dmodel+xml"/></Types>'], ['_rels/.rels', '<?xml version="1.0" encoding="UTF-8"?><Relationships xmlns="http://schemas.openxmlformats.org/package/2006/relationships"><Relationship Target="/3D/3dmodel.model" Id="rel0" Type="http://schemas.microsoft.com/3dmanufacturing/2013/01/3dmodel"/></Relationships>'],
  ['3D/3dmodel.model', '<?xml version="1.0" encoding="UTF-8"?><model unit="inch" xml:lang="en-US" xmlns="http://schemas.microsoft.com/3dmanufacturing/core/2015/02"><metadata name="Application">Amario Millwork CAD</metadata><resources><basematerials id="1">' + M.map(m => `<base name="${m.layer}" displaycolor="${hx(m.c)}"/>`).join('') + '</basematerials>' + M.map((m, k) => { const v = [], t = []; for (let i = 0; i < m.v.length; i += 3) v.push(`<vertex x="${num(m.v[i])}" y="${num(m.v[i + 1])}" z="${num(m.v[i + 2])}"/>`); for (let i = 0; i < m.t.length; i += 3) t.push(`<triangle v1="${m.t[i]}" v2="${m.t[i + 1]}" v3="${m.t[i + 2]}"/>`); return `<object id="${k + 2}" type="model" name="${m.name}" pid="1" pindex="${k}"><mesh><vertices>${v.join('')}</vertices><triangles>${t.join('')}</triangles></mesh></object>`; }).join('') + '</resources><build>' + M.map((m, k) => `<item objectid="${k + 2}"/>`).join('') + '</build></model>']]); }
function toDAE() { const M = needSolids(), id = k => 'part' + (k + 1); return '<?xml version="1.0" encoding="utf-8"?>\n<COLLADA xmlns="http://www.collada.org/2005/11/COLLADASchema" version="1.4.1"><asset><contributor><authoring_tool>Amario Millwork CAD</authoring_tool></contributor><created>' + new Date().toISOString().slice(0, 19) + 'Z</created><modified>' + new Date().toISOString().slice(0, 19) + 'Z</modified><unit name="inch" meter="0.0254"/><up_axis>Z_UP</up_axis></asset><library_effects>' + M.map((m, k) => `<effect id="${id(k)}-fx"><profile_COMMON><technique sid="common"><lambert><diffuse><color>${num(m.c.r)} ${num(m.c.g)} ${num(m.c.b)} 1</color></diffuse></lambert></technique></profile_COMMON></effect>`).join('') + '</library_effects><library_materials>' + M.map((m, k) => `<material id="${id(k)}-mat" name="${m.layer}"><instance_effect url="#${id(k)}-fx"/></material>`).join('') + '</library_materials><library_geometries>' + M.map((m, k) => `<geometry id="${id(k)}-geo" name="${m.name}"><mesh><source id="${id(k)}-pos"><float_array id="${id(k)}-arr" count="${m.v.length}">${m.v.map(num).join(' ')}</float_array><technique_common><accessor source="#${id(k)}-arr" count="${m.v.length / 3}" stride="3"><param name="X" type="float"/><param name="Y" type="float"/><param name="Z" type="float"/></accessor></technique_common></source><vertices id="${id(k)}-vtx"><input semantic="POSITION" source="#${id(k)}-pos"/></vertices><triangles material="mat" count="${m.t.length / 3}"><input semantic="VERTEX" source="#${id(k)}-vtx" offset="0"/><p>${m.t.join(' ')}</p></triangles></mesh></geometry>`).join('') + '</library_geometries><library_visual_scenes><visual_scene id="scene" name="scene">' + M.map((m, k) => `<node id="${id(k)}" name="${m.name}"><instance_geometry url="#${id(k)}-geo"><bind_material><technique_common><instance_material symbol="mat" target="#${id(k)}-mat"/></technique_common></bind_material></instance_geometry></node>`).join('') + '</visual_scene></library_visual_scenes><scene><instance_visual_scene url="#scene"/></scene></COLLADA>\n'; }
function toGLB() { const M = needSolids(), J = { asset: { version: '2.0', generator: 'Amario Millwork CAD' }, scene: 0, scenes: [{ nodes: M.map((m, i) => i) }], nodes: [], meshes: [], materials: [], accessors: [], bufferViews: [], buffers: [] }, bins = []; let off = 0; M.forEach((m, k) => { const F = new Float32Array(m.t.length * 3); let mn = [1e30, 1e30, 1e30], mx = [-1e30, -1e30, -1e30]; m.t.forEach((j, i) => { const w = [m.v[j * 3] * 0.0254, m.v[j * 3 + 2] * 0.0254, -m.v[j * 3 + 1] * 0.0254]; for (let a = 0; a < 3; a++) { F[i * 3 + a] = w[a]; mn[a] = Math.min(mn[a], F[i * 3 + a]); mx[a] = Math.max(mx[a], F[i * 3 + a]); } });
    J.nodes.push({ name: m.name, mesh: k }); J.meshes.push({ name: m.name, primitives: [{ attributes: { POSITION: k }, material: k }] }); J.materials.push({ name: m.layer, doubleSided: true, pbrMetallicRoughness: { baseColorFactor: [m.c.r, m.c.g, m.c.b, 1], metallicFactor: 0, roughnessFactor: 0.8 } }); J.bufferViews.push({ buffer: 0, byteOffset: off, byteLength: F.byteLength }); J.accessors.push({ bufferView: k, componentType: 5126, count: m.t.length, type: 'VEC3', min: mn, max: mx }); bins.push(new Uint8Array(F.buffer)); off += F.byteLength; });
  J.buffers.push({ byteLength: off }); let js = JSON.stringify(J); while (new TextEncoder().encode(js).length % 4) js += ' '; const jb = new TextEncoder().encode(js), B = new Uint8Array(28 + jb.length + off), d = new DataView(B.buffer); d.setUint32(0, 0x46546C67, true); d.setUint32(4, 2, true); d.setUint32(8, B.length, true); d.setUint32(12, jb.length, true); d.setUint32(16, 0x4E4F534A, true); B.set(jb, 20); let q = 20 + jb.length; d.setUint32(q, off, true); d.setUint32(q + 4, 0x004E4942, true); q += 8; bins.forEach(b => { B.set(b, q); q += b.length; }); return B; }
function toPoints(sep) { const L = [], pts = doc.objects.filter(o => o.type === 'point' || o.type === 'cloud'); if (!pts.length) throw new Error('there are no points or point clouds in it'); pts.forEach(o => { if (o.type === 'point') return L.push(o.p.map(num).join(sep)); const P = meshWorld(o), K = o.cdata && MESH.get(o.cdata), c = K && K.length === P.length; for (let i = 0; i < P.length; i += 3) L.push(num(P[i]) + sep + num(P[i + 1]) + sep + num(P[i + 2]) + (c ? [0, 1, 2].map(k => sep + Math.round(K[i + k] * 255)).join('') : '')); }); return L.join('\n') + '\n'; }
const sheetNow = () => { if (!doc.objects.some(o => shown(o) && o.type !== 'cloud')) throw new Error('there is nothing to draw on a sheet'); return sheetModel(Object.assign({ date: new Date().toLocaleDateString() }, doc.sheet || { paper: 'Tabloid 17 x 11', scale: 0, title: docName, by: 'Amarioworks' })); };
const FTYPES = [
  ['json', 'Amario Millwork drawing', () => serialize(), 'Keeps everything'],
  ['3dm', 'Rhino 3D model', async () => { const r = await make3dm(); if (r.skipped) log(`${r.skipped} object${r.skipped > 1 ? 's' : ''} could not be written to the Rhino file.`, true); return r.bytes; }, 'Rhino'],
  ['dxf', 'AutoCAD drawing exchange', () => toDXF(), 'AutoCAD, Fusion, CNC software'],
  ['step', 'STEP solid model', () => { const r = toSTEP(); if (!r) throw new Error('there are no closed solids in it'); return r.text; }, 'SolidWorks, Inventor, Fusion', ['stp']],
  ['stl', 'STL mesh', toSTL, '3D printing, CNC carving'], ['3mf', '3MF model', to3MF, '3D printing, keeps parts and colors'], ['obj', 'OBJ mesh', toOBJ, 'Most 3D programs'],
  ['dae', 'Collada', toDAE, 'SketchUp, Blender'], ['glb', 'glTF binary', toGLB, 'Web and phone viewers'], ['ply', 'PLY mesh or point cloud', toPLY, 'Scans and meshes'], ['xyz', 'XYZ points', () => toPoints(' '), 'Point clouds'], ['csv', 'CSV points', () => toPoints(','), 'Spreadsheets'],
  ['pdf', 'PDF drawing sheet', () => sheetPDF(sheetNow()), 'Four views, uses your Layout settings'], ['svg', 'SVG drawing sheet', () => new XMLSerializer().serializeToString(sheetSVG(sheetNow())), 'Illustrator, laser cutting']];
const ftype = x => FTYPES.find(t => t[0] === x || (t[4] || []).includes(x)); let docName = 'millwork-drawing', docFile = null;
const DIRECT = /\.(json|csv|pdf|svg|txt|step|stl|zip|png)$/i; // what the Claude page may save without a zip around it
async function makeData(ext, only) { const t = ftype(ext); if (ext === '3dm') { log('Writing the Rhino file…'); await ensureRhino(); } const all = doc.objects; if (only) doc.objects = all.filter(o => only.has(o.id)); try { const r = t[2](); if (!(r instanceof Promise)) return r; return await r; } finally { doc.objects = all; } }
async function writeAs(filename, only, handle) { const m = filename.match(/\.([a-z0-9]+)$/i), ext = m ? m[1].toLowerCase() : '', t = ftype(ext); if (!t) { log(`${filename}: there is no file type for .${ext || '?'} here.`, true); return false; } let data; try { data = await makeData(ext, only); } catch (e) { log(`${filename} was not saved: ${e.message || e}.`, true); return false; }
  if (handle) { try { const w = await handle.createWritable(); await w.write(data); await w.close(); log(`Saved ${filename}.`); } catch (e) { log(`${filename} could not be written: ${e.message || e}`, true); return false; } }
  else if (webSave || DIRECT.test(filename)) { if (ext === 'json' && !dl) await saveFile(filename, data, 'Drawing file'); else await saveBin(filename, data, `Saved ${filename}.`); } else { const z = filename.replace(/\.[^.]+$/, '') + '-' + ext + '.zip'; await saveBin(z, zipOne(filename, typeof data === 'string' ? new TextEncoder().encode(data) : data), `Saved ${z}. Unzip it to get ${filename}; this page is not allowed to save a .${ext} directly.`); }
  if (!only && (ext === 'json' || ext === '3dm')) { docName = filename.replace(/\.[^.]+$/, ''); docFile = handle || null; savedDoc = JSON.stringify(doc); if (hist[hi]) hist[hi] = savedDoc; } return true; }
const saveDlg = document.createElement('dialog'); saveDlg.id = 'savedlg'; saveDlg.innerHTML = '<h2>Save as</h2><form id="saveform"><label>File name<input type="text" id="savename" autocomplete="off"></label><label>Save as type<select id="savetype"></select></label><p class="note" id="savenote"></p><div class="btns"><button class="btn pri" type="submit">Save</button><button class="btn" type="button" id="savecancel">Cancel</button></div></form>'; document.body.appendChild(saveDlg);
function askSave(ext, only) { return new Promise(res => { const S = $('#savetype'), N = $('#savename'); S.textContent = ''; FTYPES.forEach(t => { const o = document.createElement('option'); o.value = t[0]; o.textContent = `${t[1]} (*.${t[0]})`; S.appendChild(o); }); S.value = ext; N.value = docName; $('#savedlg h2').textContent = only ? 'Export selected' : 'Save as'; const note = () => { $('#savenote').textContent = 'For: ' + ftype(S.value)[3] + '.'; }; S.onchange = note; note(); let out = null; $('#saveform').onsubmit = e => { e.preventDefault(); const n = N.value.trim().replace(/[\\/:*?"<>|]/g, '_') || docName, m = n.match(/\.([a-z0-9]+)$/i); out = m && ftype(m[1].toLowerCase()) ? n.replace(/\.[^.]+$/, '') + '.' + S.value : n + '.' + S.value; saveDlg.close(); }; $('#savecancel').onclick = () => saveDlg.close(); saveDlg.onclose = () => res(out); saveDlg.showModal(); N.select(); }); }
async function saveAs(ext, only) { ext = ext || 'json';
  if (webSave && window.showSaveFilePicker) { const L = [ftype(ext), ...FTYPES.filter(t => t[0] !== ext)]; try { const hd = await window.showSaveFilePicker({ suggestedName: docName + '.' + ext, excludeAcceptAllOption: true, types: L.map(t => ({ description: t[1], accept: { ['application/x-amario-' + t[0]]: ['.' + t[0], ...(t[4] || []).map(x => '.' + x)] } })) }); return writeAs(hd.name, only, hd); } catch (e) { if (e && e.name === 'AbortError') return log('Save cancelled.'); } }
  const n = await askSave(ext, only); if (!n) return log('Save cancelled.'); return writeAs(n, only, null); }
def('SaveAs', async () => saveAs('json'));
def('Save', async () => { if (docFile) return writeAs(docFile.name, null, docFile); return saveAs('json'); });
def('Export', async () => { const ids = await getObjects('Select objects to export, then Done'); return saveAs('dxf', new Set(ids)); }, ['exportselected']);
[['Export3dm', '3dm', ['save3dm', 'saveas3dm']], ['ExportDXF', 'dxf', ['dxf']], ['ExportSTEP', 'step', ['step', 'exportstp']], ['ExportSTL', 'stl', ['stl']], ['ExportOBJ', 'obj', []], ['Export3MF', '3mf', []], ['ExportDAE', 'dae', ['exportcollada']], ['ExportGLB', 'glb', ['exportgltf']]].forEach(([c, x, al]) => def(c, async () => saveAs(x), al));
addEventListener('keydown', e => { if (!(e.ctrlKey || e.metaKey) || e.altKey || e.key.toLowerCase() !== 's') return; e.preventDefault(); if (document.querySelector('dialog[open]') || (!sed.hidden && !edOn() && sed.contains(document.activeElement))) return; e.stopPropagation(); if (!req && !running) run(e.shiftKey ? 'SaveAs' : 'Save'); }, true);
let occt = null; function ensureOcct() { if (occt) return Promise.resolve(); return loadScript('./occt-import-js.js').then(() => new Promise(res => { window.occtimportjs({ locateFile: f => './' + f }).then(m => { try { delete m.then; } catch (e) {} occt = m; res(); }); })); }
async function parseOcct(buf, kind, name) { await ensureOcct(); const o = occt, u8 = new Uint8Array(buf), r = kind === 'step' ? o.ReadStepFile(u8, { linearUnit: 'inch' }) : o.ReadIgesFile(u8, { linearUnit: 'inch' }); if (!r || !r.success) throw new Error('the file could not be read'); const objs = [];
  r.meshes.forEach(m => { const pos = m.attributes.position.array, ix = m.index.array, f = new Float32Array(ix.length * 3); for (let k = 0; k < ix.length; k++) { f[k * 3] = pos[ix[k] * 3]; f[k * 3 + 1] = pos[ix[k] * 3 + 1]; f[k * 3 + 2] = pos[ix[k] * 3 + 2]; } if (!f.length) return; const ob = trisToObj(f, m.name || name); if (isWatertight(f)) ob.part = true; objs.push(ob); }); return { objs, scale: 1 }; }

/* ---------- layout sheet: four views, title block, PDF and SVG ---------- */
const PAPERS = { 'Letter 11 x 8.5': [11, 8.5], 'Tabloid 17 x 11': [17, 11], 'Arch C 24 x 18': [24, 18], 'Arch D 36 x 24': [36, 24], 'A4': [11.693, 8.268], 'A3': [16.535, 11.693] };
const SCALES = [['1 : 1', 1], ['1 : 2', 1 / 2], ['1 : 4', 1 / 4], ['1 : 8', 1 / 8], ['1 : 12  (1" = 1\')', 1 / 12], ['1 : 16', 1 / 16], ['1 : 24  (1/2" = 1\')', 1 / 24], ['1 : 48  (1/4" = 1\')', 1 / 48], ['1 : 96', 1 / 96]];
function sheetModel(opt) { const [W, H] = PAPERS[opt.paper] || PAPERS['Tabloid 17 x 11'], m = 0.4, g = 0.55, tb = 1.0, polys = [], texts = [];
  const VD = [{ name: 'TOP', x: V(1, 0, 0), y: V(0, 1, 0) }, { name: 'FRONT', x: V(1, 0, 0), y: V(0, 0, 1) }, { name: 'RIGHT', x: V(0, 1, 0), y: V(0, 0, 1) }, { name: 'ISOMETRIC', x: V(1, 1, 0).normalize(), y: V(-1, 1, 2).normalize() }];
  const objs = doc.objects.filter(o => shown(o) && o.type !== 'cloud'), data = VD.map(vd => { const nrm = vd.x.clone().cross(vd.y), L = [], TX = []; let x0 = Infinity, y0 = Infinity, x1 = -Infinity, y1 = -Infinity; const pr = p => { const x = p.dot(vd.x), y = p.dot(vd.y); if (x < x0) x0 = x; if (x > x1) x1 = x; if (y < y0) y0 = y; if (y > y1) y1 = y; return [x, y]; };
    objs.forEach(o => { const anno = o.type === 'dim' || o.type === 'text'; let G = null; if (anno) { G = o.type === 'dim' ? dimGeom(o) : textGeom(o); if (Math.abs(G.n.dot(nrm)) < 0.99) return; }
      tess(o).L.forEach(l => { if (l.pts.length > 1) L.push({ p: l.pts.map(pr), closed: !!l.closed }); }); if (G) { const s = o.type === 'dim' ? G.text : o.s; if (s) { const c = pr(G.mid); TX.push({ x: c[0], y: c[1], s, size: o.type === 'dim' ? G.h : o.h, ang: Math.atan2(G.x.dot(vd.y), G.x.dot(vd.x)) }); } } });
    if (!isFinite(x0)) { x0 = y0 = 0; x1 = y1 = 1; } return { L, TX, x0, y0, w: x1 - x0, h: y1 - y0, name: vd.name }; });
  const [tp, fr, rt, iso] = data, cw0 = Math.max(tp.w, fr.w), cw1 = rt.w, rh0 = tp.h, rh1 = Math.max(fr.h, rt.h), aw = W - 2 * m - 3 * g, ah = H - 2 * m - tb - 3 * g - 0.3; let s = opt.scale;
  if (!s) { const fit = Math.min(aw / Math.max(cw0 + cw1, 1e-6), ah / Math.max(rh0 + rh1, 1e-6)); const st2 = SCALES.find(q => q[1] <= fit * 1.0001); s = st2 ? st2[1] : fit; }
  const bx = m + g, by = m + tb + g, place = (d, ox, oy, sc, label) => { d.L.forEach(l => { const p = []; l.p.forEach(q => p.push(ox + (q[0] - d.x0) * sc, oy + (q[1] - d.y0) * sc)); if (l.closed) p.push(p[0], p[1]); polys.push({ p, w: 0.007 }); }); d.TX.forEach(t => texts.push({ x: ox + (t.x - d.x0) * sc, y: oy + (t.y - d.y0) * sc, s: t.s, size: Math.max(0.07, t.size * sc), ang: t.ang })); texts.push({ x: ox + d.w * sc / 2, y: oy - 0.28, s: label, size: 0.11, ang: 0 }); };
  const sname = (SCALES.find(q => Math.abs(q[1] - s) < 1e-9) || ['1 : ' + (Math.round(10 / s) / 10)])[0].split('  ')[0];
  place(fr, bx, by, s, 'FRONT   ' + sname); place(rt, bx + cw0 * s + g, by, s, 'RIGHT   ' + sname); place(tp, bx, by + rh1 * s + g + 0.3, s, 'TOP   ' + sname);
  const ix = bx + cw0 * s + g, iy = by + rh1 * s + g + 0.3, iw = W - m - g - ix, ih = H - m - g - iy; if (iw > 0.5 && ih > 0.5) { const si = Math.min(s, iw / Math.max(iso.w, 1e-6), ih / Math.max(iso.h, 1e-6)); place(iso, ix, iy, si, 'ISOMETRIC' + (Math.abs(si - s) > 1e-9 ? '   not to scale' : '   ' + sname)); }
  const rect = (x, y, w, h, lw) => polys.push({ p: [x, y, x + w, y, x + w, y + h, x, y + h, x, y], w: lw }), line = (x0, y0, x1, y1) => polys.push({ p: [x0, y0, x1, y1], w: 0.01 }); rect(m, m, W - 2 * m, H - 2 * m, 0.02);
  const tw = Math.min(6.5, W - 2 * m), tx = W - m - tw, ty = m; rect(tx, ty, tw, tb, 0.012); line(tx, ty + 0.42, tx + tw, ty + 0.42); line(tx + tw * 0.4, ty, tx + tw * 0.4, ty + 0.42); line(tx + tw * 0.7, ty, tx + tw * 0.7, ty + 0.42);
  const lab = (x, y, a, b2) => { texts.push({ x, y: y + 0.25, s: a, size: 0.065, ang: 0, left: true }); texts.push({ x, y: y + 0.07, s: b2, size: 0.12, ang: 0, left: true }); };
  texts.push({ x: tx + 0.12, y: ty + 0.6, s: opt.title || 'Untitled', size: 0.24, ang: 0, left: true }); lab(tx + 0.12, ty, 'DRAWN BY', opt.by || ''); lab(tx + tw * 0.4 + 0.12, ty, 'DATE', opt.date || ''); lab(tx + tw * 0.7 + 0.12, ty, 'SCALE', sname);
  return { W, H, polys, texts, scale: s, sname }; }
function sheetSVG(M) { const NS = 'http://www.w3.org/2000/svg', svg = document.createElementNS(NS, 'svg'); svg.setAttribute('xmlns', NS); svg.setAttribute('viewBox', `0 0 ${M.W} ${M.H}`); svg.setAttribute('width', M.W + 'in'); svg.setAttribute('height', M.H + 'in'); const bg = document.createElementNS(NS, 'rect'); bg.setAttribute('width', M.W); bg.setAttribute('height', M.H); bg.setAttribute('fill', '#fff'); svg.appendChild(bg); const r = x => +x.toFixed(4);
  const byW = {}; M.polys.forEach(pl => { let d = ''; for (let i = 0; i < pl.p.length; i += 2) d += (i ? 'L' : 'M') + r(pl.p[i]) + ' ' + r(M.H - pl.p[i + 1]); (byW[pl.w] = byW[pl.w] || []).push(d); });
  Object.entries(byW).forEach(([w, ds]) => { const p = document.createElementNS(NS, 'path'); p.setAttribute('d', ds.join('')); p.setAttribute('fill', 'none'); p.setAttribute('stroke', '#000'); p.setAttribute('stroke-width', w); p.setAttribute('stroke-linejoin', 'round'); svg.appendChild(p); });
  M.texts.forEach(t => { const e = document.createElementNS(NS, 'text'); e.textContent = t.s; e.setAttribute('font-size', r(t.size)); e.setAttribute('font-family', 'Helvetica, Arial, sans-serif'); e.setAttribute('fill', '#000'); if (!t.left) e.setAttribute('text-anchor', 'middle'); const x = r(t.x), y = r(M.H - t.y); e.setAttribute('transform', `translate(${x} ${y}) rotate(${r(-t.ang * 180 / Math.PI)})`); if (!t.left) e.setAttribute('dy', r(t.size * 0.35)); svg.appendChild(e); }); return svg; }
function sheetPDF(M) { const f = x => (Math.abs(x) < 1e-6 ? 0 : x).toFixed(3).replace(/\.?0+$/, ''), enc = s => { let o = ''; for (const ch of String(s)) { let c = ch.charCodeAt(0); if (ch === '″') c = 34; else if (ch === '′') c = 39; else if (c > 255) c = 63; const q = String.fromCharCode(c); o += (q === '(' || q === ')' || q === '\\') ? '\\' + q : q; } return o; }; let c = '0 0 0 RG 0 0 0 rg 1 j 1 J\n', lw = null;
  M.polys.forEach(pl => { if (pl.w !== lw) { lw = pl.w; c += f(lw * 72) + ' w\n'; } for (let i = 0; i < pl.p.length; i += 2) c += f(pl.p[i] * 72) + ' ' + f(pl.p[i + 1] * 72) + (i ? ' l\n' : ' m\n'); c += 'S\n'; });
  M.texts.forEach(t => { const sz = t.size * 72, cs = Math.cos(t.ang), sn = Math.sin(t.ang), w = t.left ? 0 : 0.52 * sz * String(t.s).length, x = t.x * 72 - cs * w / 2 + (t.left ? 0 : sn * sz * 0.35), y = t.y * 72 - sn * w / 2 - (t.left ? 0 : cs * sz * 0.35); c += `BT /F1 ${f(sz)} Tf ${f(cs)} ${f(sn)} ${f(-sn)} ${f(cs)} ${f(x)} ${f(y)} Tm (${enc(t.s)}) Tj ET\n`; });
  const objs = ['<< /Type /Catalog /Pages 2 0 R >>', '<< /Type /Pages /Kids [3 0 R] /Count 1 >>', `<< /Type /Page /Parent 2 0 R /MediaBox [0 0 ${f(M.W * 72)} ${f(M.H * 72)}] /Contents 4 0 R /Resources << /Font << /F1 5 0 R >> >> >>`, `<< /Length ${c.length} >>\nstream\n${c}endstream`, '<< /Type /Font /Subtype /Type1 /BaseFont /Helvetica /Encoding /WinAnsiEncoding >>'];
  let out = '%PDF-1.4\n', offs = []; objs.forEach((o, i) => { offs.push(out.length); out += `${i + 1} 0 obj\n${o}\nendobj\n`; }); const xr = out.length; out += `xref\n0 ${objs.length + 1}\n0000000000 65535 f \n` + offs.map(o => String(o).padStart(10, '0') + ' 00000 n \n').join('') + `trailer\n<< /Size ${objs.length + 1} /Root 1 0 R >>\nstartxref\n${xr}\n%%EOF\n`;
  const b = new Uint8Array(out.length); for (let i = 0; i < out.length; i++) b[i] = out.charCodeAt(i) & 255; return b; }
const layDlg = document.createElement('dialog'); layDlg.id = 'laydlg'; layDlg.innerHTML = '<h2>Layout sheet</h2><div id="layopts"><label>Paper<select id="laypaper"></select></label><label>Scale<select id="layscale"></select></label><label>Title<input type="text" id="laytitle"></label><label>Drawn by<input type="text" id="layby"></label></div><div id="layprev"></div><div class="dlgbtns"><button type="button" class="btn" id="layclose">Close</button><button type="button" class="btn" id="laysvg">Save SVG</button><button type="button" class="btn pri" id="laypdf">Save PDF</button></div>'; document.body.appendChild(layDlg);
def('Layout', async () => { if (!doc.objects.some(shown)) return log('There is nothing to put on a sheet yet.'); const P = $('#laypaper'), S = $('#layscale'), so = doc.sheet || (doc.sheet = { paper: 'Tabloid 17 x 11', scale: 0, title: '', by: 'Amarioworks' });
  P.textContent = ''; Object.keys(PAPERS).forEach(k => { const o = document.createElement('option'); o.textContent = k; P.appendChild(o); }); S.textContent = ''; [['Fit to sheet', 0]].concat(SCALES).forEach(([t, v]) => { const o = document.createElement('option'); o.textContent = t; o.value = v; S.appendChild(o); });
  P.value = so.paper; S.value = so.scale; $('#laytitle').value = so.title; $('#layby').value = so.by; let M;
  const redraw = () => { so.paper = P.value; so.scale = +S.value; so.title = $('#laytitle').value; so.by = $('#layby').value; M = sheetModel(Object.assign({ date: new Date().toLocaleDateString() }, so)); const pv = $('#layprev'); pv.textContent = ''; const svg = sheetSVG(M); svg.removeAttribute('width'); svg.removeAttribute('height'); pv.appendChild(svg); };
  [P, S, $('#laytitle'), $('#layby')].forEach(e => { e.onchange = redraw; }); redraw(); $('#layclose').onclick = () => layDlg.close();
  $('#laypdf').onclick = () => saveBin('millwork-sheet.pdf', sheetPDF(M), `Saved millwork-sheet.pdf (${so.paper}, scale ${M.sname}).`); $('#laysvg').onclick = () => saveBin('millwork-sheet.svg', new XMLSerializer().serializeToString(sheetSVG(M)), 'Saved millwork-sheet.svg.'); dirty = true; layDlg.showModal(); }, ['sheet', 'print']); CMD.layout.quiet = true;

/* ---------- dynamic input: prompt and value boxes at the cursor ---------- */
var dynEl = $('#dyn'), dyn1 = $('#dyn1'), dyn2 = $('#dyn2'), dynLock = {}, dynReq = null, dynLast = null; try { st.dyn = localStorage.getItem('amario-cad-dyn') !== '0'; } catch (e) { st.dyn = true; }
const dynMode = () => !!(req && req.kind === 'point' && st.dyn && !req.axis && !req.nodyn);
function dynHide() { if (!dynEl) return; dynEl.style.display = 'none'; dynLock = {}; dynReq = null; if (document.activeElement === dyn1 || document.activeElement === dyn2) document.activeElement.blur(); }
function dynShow(v, x, y, p) { if (!dynEl) return; if (!dynMode()) return dynHide(); if (dynReq !== req) { dynReq = req; dynLock = {}; dyn1.value = dyn2.value = ''; dyn1.classList.remove('lock'); dyn2.classList.remove('lock'); }
  dynLast = { v, x, y }; const cp = v.cp, R = viewsEl.getBoundingClientRect(), pr = v.el.getBoundingClientRect(), polar = !!req.base, len = q => fmt(q).replace(/"$/, '');
  $('#dynp').textContent = req.prompt; $('#dynl1').textContent = req.rect ? 'Length' : polar ? 'Dist' : 'X'; $('#dynl2').textContent = req.rect ? 'Width' : polar ? 'Angle' : 'Y'; let a, b;
  if (req.rect) { const d = p.clone().sub(req.base); a = len(Math.abs(d.dot(cp.x)) / req.rect); b = len(Math.abs(d.dot(cp.y)) / req.rect); } else if (polar) { const d = p.clone().sub(req.base), dx = d.dot(cp.x), dy = d.dot(cp.y); a = len(Math.hypot(dx, dy)); b = (Math.round(((Math.atan2(dy, dx) * 180 / Math.PI) + 360) % 360 * 10) / 10) + '°'; } else { const e = p.clone().sub(cp.o || ZERO); a = len(e.dot(cp.x)); b = len(e.dot(cp.y)); }
  if (dynLock.a == null && document.activeElement !== dyn1) dyn1.value = a; if (dynLock.b == null && document.activeElement !== dyn2) dyn2.value = b; dynEl.style.display = 'flex';
  dynEl.classList.toggle('noprompt', !st.opt.dynText); dynPlace(v, x, y, null); }
// puts the boxes beside the shape being drawn, never on top of it: the free side nearest the cursor, and the same side as before while it still fits
let dynSide = 'below';
function dynPlace(v, x, y, L) { if (!dynEl || dynEl.style.display === 'none') return; const R = viewsEl.getBoundingClientRect(), pr = v.el.getBoundingClientRect(), ox = pr.left - R.left, oy = pr.top - R.top, w = dynEl.offsetWidth, h = dynEl.offsetHeight, set = (l, t) => { dynEl.style.left = Math.max(2, Math.min(R.width - w - 2, ox + l)) + 'px'; dynEl.style.top = Math.max(2, Math.min(R.height - h - 2, oy + t)) + 'px'; };
  dynEl.style.pointerEvents = isPhone() || matchMedia('(pointer: coarse)').matches ? '' : 'none'; if (isPhone()) return set(6, 46); let x0 = x, x1 = x, y0 = y, y1 = y, n = 0; const add = p => { if (n++ > 800) return; const s = toScreen(p, v); if (!(s.z <= 1)) return; const sx = Math.max(0, Math.min(v.w, s.x)), sy = Math.max(0, Math.min(v.h, s.y)); if (sx < x0) x0 = sx; if (sx > x1) x1 = sx; if (sy < y0) y0 = sy; if (sy > y1) y1 = sy; };
  if (req && req.base) add(req.base); (L || []).forEach(l => (l.pts || l).forEach(add)); const g = 20, cl = (q, m) => Math.max(4, Math.min(m - 4, q)), cx = cl(x + g, v.w - w), cy = cl(y + g, v.h - h);
  const at = { below: [cx, y1 + g, y1 + g + h <= v.h - 4, y1 - y], right: [x1 + g, cy, x1 + g + w <= v.w - 4, x1 - x], above: [cx, y0 - g - h, y0 - g - h >= 4, y - y0], left: [x0 - g - w, cy, x0 - g - w >= 4, x - x0] };
  const fit = Object.keys(at).filter(k => at[k][2]).sort((p, q) => at[p][3] - at[q][3]); if (!fit.length) return set(x > v.w / 2 ? 6 : v.w - w - 6, y > v.h / 2 ? 34 : v.h - h - 6); if (!fit.includes(dynSide) || at[dynSide][3] > at[fit[0]][3] + 60) dynSide = fit[0]; set(at[dynSide][0], at[dynSide][1]); }
function dynApply(v, r, p) { const cp = v.cp, A1 = dynLock.a != null ? parseLen(dynLock.a) : NaN;
  if (r.rect) { const d = p.clone().sub(r.base), dx = d.dot(cp.x), dy = d.dot(cp.y), B0 = dynLock.b != null ? parseLen(dynLock.b) : NaN, sg = (n, c) => (c < -1e-9 ? -1 : 1) * n * r.rect; return r.base.clone().addScaledVector(cp.x, isNaN(A1) ? dx : sg(A1, dx)).addScaledVector(cp.y, isNaN(B0) ? dy : sg(B0, dy)); }
  if (r.base) { const d = p.clone().sub(r.base), dx = d.dot(cp.x), dy = d.dot(cp.y), B1 = dynLock.b != null ? parseFloat(dynLock.b) : NaN; if (isNaN(A1) && isNaN(B1)) return p; const L = isNaN(A1) ? Math.hypot(dx, dy) : A1, an = isNaN(B1) ? Math.atan2(dy, dx) : B1 * Math.PI / 180; return r.base.clone().addScaledVector(cp.x, L * Math.cos(an)).addScaledVector(cp.y, L * Math.sin(an)).addScaledVector(cp.n, d.dot(cp.n)); }
  const O = cp.o || ZERO, e = p.clone().sub(O), B2 = dynLock.b != null ? parseLen(dynLock.b) : NaN; if (isNaN(A1) && isNaN(B2)) return p; return O.clone().addScaledVector(cp.x, isNaN(A1) ? e.dot(cp.x) : A1).addScaledVector(cp.y, isNaN(B2) ? e.dot(cp.y) : B2).addScaledVector(cp.n, e.dot(cp.n)); }
function dynPrompt() { if (!dynEl) return; if (!dynMode()) return dynHide(); if (isPhone() && av && av.w > 2) { const r = pointAt(av, av.w / 2, av.h / 2); if (r) dynShow(av, av.w / 2, av.h / 2, r.p); } else if (dynReq !== req && dynLast && dynEl.style.display !== 'none') { const r = pointAt(dynLast.v, dynLast.x, dynLast.y); if (r) dynShow(dynLast.v, dynLast.x, dynLast.y, r.p); } }
function dynAccept() { if (!dynMode()) return; if (!dynLast) return submit(dyn1.value); const r = pointAt(dynLast.v, dynLast.x, dynLast.y); if (!r) return; dyn1.blur(); dyn2.blur(); answer({ pt: r.p }); }
[[dyn1, 'a', dyn2], [dyn2, 'b', dyn1]].forEach(([el, k, other]) => { el.addEventListener('input', () => { dynLock[k] = el.value.trim() ? el.value.trim() : null; el.classList.toggle('lock', dynLock[k] != null); if (dynLast && dynMode()) hover(dynLast.v, dynLast.x, dynLast.y); });
  el.addEventListener('keydown', e => { e.stopPropagation(); if (e.key === 'Enter') { e.preventDefault(); if (k === 'a' && req && req.rect && dynLock.b == null) { other.focus(); other.select(); } else dynAccept(); } else if (e.key === 'Escape') { e.preventDefault(); el.blur(); cancel(); } else if (e.key === 'Tab' || (k === 'a' && (e.key === ',' || e.key === '<'))) { e.preventDefault(); other.focus(); other.select(); } });
  el.addEventListener('pointerdown', e => e.stopPropagation()); });
def('DynamicInput', async () => { st.dyn = !st.dyn; try { localStorage.setItem('amario-cad-dyn', st.dyn ? '1' : '0'); } catch (e) {} if (!st.dyn) dynHide(); syncStatus(); log(st.dyn ? 'Dynamic input is on: while picking a point, type a distance, press Tab for the angle, and Enter or click to place it.' : 'Dynamic input is off.'); }, ['dyn', 'dynmode']); CMD.dynamicinput.quiet = true;

def('SelectionMenu', async () => { st.selMenu = !st.selMenu; try { localStorage.setItem('amario-cad-selmenu', st.selMenu ? '1' : '0'); } catch (e) {} syncStatus(); log(st.selMenu ? 'Selection menu is on: when a click could mean more than one object, a list asks which one.' : 'Selection menu is off: a click takes the nearest object.'); }, ['selectioncycling', 'selcycle']); CMD.selectionmenu.quiet = true;
/* ---------- quick views: turn the view and make it the construction plane, also in the middle of a command ---------- */
function swapShade() { av.display = av.display === 'wireframe' ? 'shaded' : 'wireframe'; $('#dispsel').value = av.display; if (!sel.size) refreshProps(); draw(); log(av.display === 'wireframe' ? 'Wireframe.' : 'Shaded.'); }
def('SetView', async () => { const N = ['Top', 'Bottom', 'Left', 'Right', 'Front', 'Back', 'Perspective'], r = await ask({ kind: 'option', prompt: 'Set view', options: ['World', 'CPlane', ...N] }), q = r.opt === 'World' || r.opt === 'CPlane' ? await ask({ kind: 'option', prompt: 'Which view', options: N }) : r; if (q.opt) goView(av, q.opt); });
def('SwapShaded', async () => swapShade(), ['sv']); CMD.swapshaded.quiet = true;
const QUICKV = { vt: 'Top', vb: 'Bottom', vf: 'Front', vba: 'Back', vr: 'Right', vl: 'Left', vp: 'Perspective' };
function quickView(k) { const n = QUICKV[k], v = av; goView(v, n); if (n !== 'Perspective') { v.cpKeep = true; log(`${n} view. The construction plane is now ${n}.`); } else log(v.cpKeep ? 'Perspective view. The construction plane stays where it was set.' : 'Perspective view.'); }
def('ViewIsometric', async () => cubeIso(av, [1, -1, 1]), ['vi']); CMD.viewisometric.quiet = true;
Object.entries(QUICKV).forEach(([k, n]) => { def('View' + n, async () => quickView(k), [k]); CMD['view' + n.toLowerCase()].quiet = true; });
/* ---------- view cube ---------- */
const CUBE_FACES = [['Top', [1, 0, 0], [0, -1, 0], [0, 0, 1]], ['Bottom', [1, 0, 0], [0, 1, 0], [0, 0, -1]], ['Front', [1, 0, 0], [0, 0, -1], [0, -1, 0]], ['Back', [-1, 0, 0], [0, 0, -1], [0, 1, 0]], ['Right', [0, 1, 0], [0, 0, -1], [1, 0, 0]], ['Left', [0, -1, 0], [0, 0, -1], [-1, 0, 0]]];
function cubeIso(v, c) { if (v.ortho) setView(v, 'Perspective'); v.dirv = v.upv = null; v.ph = Math.asin(c[2] / Math.sqrt(3)); v.th = Math.atan2(c[1], c[0]); zoomExtents(null, null, v); }
// the corner nearest to the pointer, with room around it so it is easy to hit
function cubeCorner(v, box, e) { const r = box.getBoundingClientRect(), k = r.width / 74, m = v.cam.matrixWorldInverse.elements, mx = e.clientX - r.left - r.width / 2, my = e.clientY - r.top - r.height / 2; let best = null, bd = e.pointerType === 'touch' ? 15 : 12;
  for (const x of [-1, 1]) for (const y of [-1, 1]) for (const z of [-1, 1]) { if (![[x, 0, 0], [0, y, 0], [0, 0, z]].some(n => m[2] * n[0] + m[6] * n[1] + m[10] * n[2] > 0.08)) continue; const d = Math.hypot((m[0] * x + m[4] * y + m[8] * z) * 23 * k - mx, -(m[1] * x + m[5] * y + m[9] * z) * 23 * k - my); if (d < bd) { bd = d; best = [x, y, z].join(','); } } return best; }
function cubeLook(v, name) { const n = CUBE_FACES.find(f => f[0] === name)[3]; if (v.ortho) return goView(v, name); v.dirv = v.upv = null; v.ph = Math.max(-1.5, Math.min(1.5, Math.asin(n[2]))); v.th = n[2] ? -Math.PI / 2 : Math.atan2(n[1], n[0]); zoomExtents(null, null, v); }
views.forEach(v => { const box = document.createElement('div'); box.className = 'vcube'; box.setAttribute('aria-label', 'View cube'); const cube = document.createElement('div'); cube.className = 'vc3'; box.appendChild(cube); const s = 46, hh = s / 2;
  CUBE_FACES.forEach(([nm, r, d, n]) => { const f = document.createElement('button'); f.type = 'button'; f.textContent = nm; f.dataset.face = nm; f.setAttribute('aria-label', nm + ' view'); [[0, 0], [1, 0], [0, 1], [1, 1]].forEach(([a, b2]) => { const k = document.createElement('i'); k.dataset.corner = [0, 1, 2].map(i => n[i] + (2 * a - 1) * r[i] + (2 * b2 - 1) * d[i]).join(','); k.style.cssText = (a ? 'right' : 'left') + ':0;' + (b2 ? 'bottom' : 'top') + ':0'; f.appendChild(k); }); const t = [0, 1, 2].map(i => (n[i] - r[i] - d[i]) * hh); f.style.transform = `matrix3d(${r[0]},${r[1]},${r[2]},0,${d[0]},${d[1]},${d[2]},0,${n[0]},${n[1]},${n[2]},0,${t[0]},${t[1]},${t[2]},1)`; cube.appendChild(f); });
  let dn = null; box.addEventListener('pointerdown', e => { e.stopPropagation(); e.preventDefault(); setActive(v); dn = { x: e.clientX, y: e.clientY, lx: e.clientX, ly: e.clientY, moved: false, face: e.target.dataset.face, corner: cubeCorner(v, box, e) }; try { box.setPointerCapture(e.pointerId); } catch (err) {} });
  const hot = c => { if (box.dataset.hot === (c || '')) return; box.dataset.hot = c || ''; box.querySelectorAll('i').forEach(i => i.classList.toggle('hot', i.dataset.corner === c)); }; box.addEventListener('pointerleave', () => hot(null));
  box.addEventListener('pointermove', e => { if (!dn) { if (e.pointerType !== 'touch') hot(cubeCorner(v, box, e)); return; } if (!dn.moved && Math.hypot(e.clientX - dn.x, e.clientY - dn.y) < 5) return; dn.moved = true; if (!v.ortho) orbit(v, (e.clientX - dn.lx) * 0.012, (e.clientY - dn.ly) * 0.012); dn.lx = e.clientX; dn.ly = e.clientY; });
  box.addEventListener('pointerup', e => { const d = dn; dn = null; if (d && !d.moved && d.corner) cubeIso(v, d.corner.split(',').map(Number)); else if (d && !d.moved && d.face) cubeLook(v, d.face); }); box.addEventListener('pointercancel', () => { dn = null; });
  box.addEventListener('dblclick', e => e.stopPropagation()); box.addEventListener('wheel', e => e.stopPropagation()); v.el.appendChild(box); v.cube = cube; });
function drawCubes() { views.forEach(v => { if (!v.cube) return; const e = v.cam.matrixWorldInverse.elements; v.cube.style.transform = `matrix3d(${e[0]},${-e[1]},${e[2]},0,${e[4]},${-e[5]},${e[6]},0,${e[8]},${-e[9]},${e[10]},0,0,0,0,1)`; }); }

/* ---------- toolbar, status, input ---------- */
const TOOLS = [['Draw'], ['Line', 'Line', 'M3 17L17 3'], ['Polyline', 'Polyline', 'M3 16L8 6L13 13L17 4'], ['Curve', 'Curve', 'M3 16C6 2 12 18 17 4'], ['InterpCrv', 'Interp', 'M3 14C6 6 9 6 10 10S15 14 17 6M3 14h.01M10 10h.01M17 6h.01'], ['Rectangle', 'Rect', 'M3 5H17V15H3Z'], ['Circle', 'Circle', 'M10 3a7 7 0 1 0 0 14a7 7 0 1 0 0-14'], ['Arc', 'Arc', 'M3 15A9 9 0 0 1 17 15'], ['Point', 'Point', 'M10 9a1 1 0 1 0 0 2a1 1 0 1 0 0-2M10 3v3M10 14v3M3 10h3M14 10h3'], ['Text', 'Text', 'M4 5V3H16V5M10 3V17M7 17H13'], ['Polygon', 'Polygon', 'M10 2L17 6V14L10 18L3 14V6Z'], ['Ellipse', 'Ellipse', 'M2 10a8 5 0 1 0 16 0a8 5 0 1 0-16 0'], ['Arc3Pt', 'Arc 3pt', 'M3 14A8 8 0 0 1 17 14M3 14h.01M17 14h.01M10 6h.01'],
  ['Solid'], ['Box', 'Box', 'M3 7L10 3L17 7V14L10 18L3 14ZM3 7L10 11L17 7M10 11V18'], ['Cylinder', 'Cyl', 'M4 6a6 2.5 0 1 0 12 0a6 2.5 0 1 0-12 0M4 6V14a6 2.5 0 0 0 12 0V6'], ['ExtrudeCrv', 'Extrude', 'M4 16H12V10H4ZM4 10L8 5H16L12 10M16 5V11L12 16'], ['Sphere', 'Sphere', 'M10 2a8 8 0 1 0 0 16a8 8 0 1 0 0-16M2 10a8 3 0 0 0 16 0'], ['Hole', 'Hole', 'M3 6H17V14H3ZM8 6V14M12 6V14M8 3V6M12 3V6'], ['MakeHole', 'Cut out', 'M3 3H17V17H3ZM7 7H13V13H7Z'], ['BooleanUnion', 'Union', 'M3 3H12V8H17V17H8V12H3Z'], ['BooleanDifference', 'Differ', 'M3 3H12V8H8V12H3ZM8 8H17V17H8Z'], ['BooleanIntersection', 'Intersect', 'M3 3H12V12H3ZM8 8H17V17H8ZM9 9H11V11H9Z'],  ['Revolve', 'Revolve', 'M10 2V18M10 4C16 4 16 8 13 10S13 16 10 16M10 4C4 4 4 8 7 10S7 16 10 16'], ['Loft', 'Loft', 'M4 5a6 2 0 1 0 12 0a6 2 0 1 0-12 0M6 15a4 1.5 0 1 0 8 0a4 1.5 0 1 0-8 0M4 5L6 15M16 5L14 15'], ['Sweep1', 'Sweep', 'M3 16C3 8 9 4 17 4M2 14H5V17H2Z'], ['FilletEdge', 'Fil edge', 'M3 17V9A6 6 0 0 1 9 3H17M3 3H17V17H3Z'], ['ChamferEdge', 'Cham edge', 'M3 17V9L9 3H17M3 3H17V17H3Z'], ['MoveEdge', 'Mv edge', 'M4 16L10 4M10 4L16 16M13 4H18M18 4L16 2M18 4L16 6'],
  ['Millwork'], ['Cabinet', 'Cabinet', 'M3 3H17V17H3ZM10 3V15M3 15H17M8 9V11M12 9V11'], ['PartList', 'Parts', 'M3 5H17M3 10H17M3 15H17M7 3V17'], ['Dim', 'Dim', 'M3 6V16M17 6V16M3 11H17M3 11L6 9M3 11L6 13M17 11L14 9M17 11L14 13'], ['DimFace', 'Dim face', 'M5 3H15V13H5ZM5 16H15M5 15V17M15 15V17M2 3V13M1 3H3M1 13H3'], ['DimAligned', 'Dim align', 'M4 13L14 5M2 11L6 15M12 3L16 7M5 17L17 7'], ['ScriptEditor', 'Scripts', 'M7 3h6v5H7a3 3 0 0 0-3 3v2h3M13 17H7v-5h6a3 3 0 0 0 3-3V7h-3'],  ['DimAngle', 'Dim angle', 'M3 16H17M3 16L13 4M11 16A8 8 0 0 0 8 10'], ['DimRadius', 'Radius', 'M10 3a7 7 0 1 0 0 14a7 7 0 1 0 0-14M10 10L15 5'], ['DimDiameter', 'Diameter', 'M10 3a7 7 0 1 0 0 14a7 7 0 1 0 0-14M5 15L15 5'], ['Leader', 'Leader', 'M3 15L9 7H17M3 15L4 11M3 15L7 14'], ['Hatch', 'Hatch', 'M3 3H17V17H3ZM3 10L10 3M3 17L17 3M10 17L17 10'], ['Layout', 'Sheet', 'M3 3H17V17H3ZM5 5H11V10H5ZM13 5H15V10H13ZM5 12H15V15H5Z'],
  ['Edit'], ['Move', 'Move', 'M10 2V18M2 10H18M10 2L7 5M10 2L13 5M10 18L7 15M10 18L13 15M2 10L5 7M2 10L5 13M18 10L15 7M18 10L15 13'], ['Copy', 'Copy', 'M3 3H12V12H3ZM8 8H17V17H8Z'], ['Rotate', 'Rotate', 'M16 10A6 6 0 1 1 10 4M10 1L13 4L10 7'], ['Scale', 'Scale', 'M3 10H10V17H3ZM10 10L17 3M12 3H17V8'], ['Mirror', 'Mirror', 'M10 2V18M7 5L2 15H7ZM13 5L18 15H13Z'], ['Offset', 'Offset', 'M3 16V8a5 5 0 0 1 5-5h9M7 16V10a3 3 0 0 1 3-3h7'], ['Rebuild', 'Rebuild', 'M3 15C6 3 12 17 17 5M3 15h.01M7.5 8h.01M12 11.5h.01M17 5h.01'], ['BlendCrv', 'Blend', 'M2 15H7M13 5H18M7 15C11 15 9 5 13 5'], ['Trim', 'Trim', 'M3 17L17 3M5 3L9 9M11 11L15 17'], ['Fillet', 'Fillet', 'M3 17H9A8 8 0 0 0 17 9V3'], ['Chamfer', 'Chamfer', 'M3 17H10L17 10V3'], ['Extend', 'Extend', 'M3 10H11M11 10L8 7M11 10L8 13M16 3V17'], ['Split', 'Split', 'M3 10H8M12 10H17M10 4V16'], ['ArrayPolar', 'Polar', 'M10 3h.01M16 7h.01M16 13h.01M10 17h.01M4 13h.01M4 7h.01M10 9a1 1 0 1 0 0 2a1 1 0 1 0 0-2'], ['ScaleNU', 'Stretch', 'M3 7H17V13H3ZM1 10H3M17 10H19'], ['Join', 'Join', 'M2 12L7 6L10 10M10 10L13 14L18 8'], ['Explode', 'Explode', 'M9 9L3 3M11 9L17 3M9 11L3 17M11 11L17 17'], ['Array', 'Array', 'M2 7H6V13H2ZM8 7H12V13H8ZM14 7H18V13H14Z'], ['Group', 'Group', 'M2 2H5M2 2V5M18 2H15M18 2V5M2 18H5M2 18V15M18 18H15M18 18V15M6 6H11V11H6ZM9 9H14V14H9Z'], ['SelFace', 'Face', 'M4 7L11 4L17 7V14L10 17L4 14ZM4 7L10 10L17 7M10 10V17M12 12.5L15 11V13.5L12 15Z'], ['PointsOn', 'Pts on', 'M3 15L8 6L13 12L17 4M2 14H4V16H2ZM7 5H9V7H7ZM12 11H14V13H12ZM16 3H18V5H16Z'], ['PointsOff', 'Pts off', 'M3 15L8 6L13 12L17 4'], ['Lock', 'Lock', 'M5 9H15V17H5ZM7 9V6a3 3 0 0 1 6 0V9'], ['Unlock', 'Unlock', 'M5 9H15V17H5ZM7 9V6a3 3 0 0 1 6 0'], ['Hide', 'Hide', 'M2 10C5 5 15 5 18 10C15 15 5 15 2 10M3 17L17 3'], ['Show', 'Show', 'M2 10C5 5 15 5 18 10C15 15 5 15 2 10M10 8a2 2 0 1 0 0 4a2 2 0 1 0 0-4'], ['Delete', 'Delete', 'M4 4L16 16M16 4L4 16'], ['Undo', 'Undo', 'M4 8H12a4 4 0 0 1 0 8H8M4 8L8 4M4 8L8 12'], ['Redo', 'Redo', 'M16 8H8a4 4 0 0 0 0 8h4M16 8L12 4M16 8L12 12'],
  ['View'], ['ZoomExtents', 'Extents', 'M9 3a6 6 0 1 0 0 12a6 6 0 1 0 0-12M13.5 13.5L18 18'], ['Zoom', 'Window', 'M3 3H13V11H3ZM13 11L18 17'], ['4View', '4 View', 'M3 3H17V17H3ZM10 3V17M3 10H17'], ['CPlane', 'CPlane', 'M3 13L10 9L17 13L10 17ZM10 9V3M10 3L8 5M10 3L12 5'], ['ClippingPlane', 'Section', 'M3 5H17V15H3ZM10 2V18'], ['NamedView', 'Views', 'M3 5H17V15H3ZM3 8H17M6 11H11'], ['ZoomSelected', 'Zoom sel', 'M9 3a6 6 0 1 0 0 12a6 6 0 1 0 0-12M13.5 13.5L18 18M7 7H11V11H7Z'], ['Isolate', 'Isolate', 'M3 3H8V8H3ZM12 12H17V17H12ZM12 3h5v5M3 12v5h5'], ['File'], ['Export3dm', 'Save 3dm', 'M4 3H13L16 6V17H4ZM7 13L10 16L13 13M10 9V16'], ['ExportSTEP', 'STEP', 'M3 7L10 3L17 7V14L10 18L3 14ZM3 7L10 11L17 7M10 11V18'], ['ImportPointCloud', 'Scan', 'M4 13h.01M7 16h.01M11 14h.01M15 16h.01M5 9h.01M15 11h.01M10 2V10M7 7L10 10L13 7'], ['Open', 'Open', 'M2 16V4H8L10 6H16V9M2 16L5 9H19L16 16Z'], ['Import', 'Import', 'M10 2V12M10 12L6 8M10 12L14 8M3 13V17H17V13'], ['SaveAs', 'Save', 'M10 3V13M10 13L6 9M10 13L14 9M3 17H17'], ['Options', 'Options', 'M10 7a3 3 0 1 0 0 6a3 3 0 1 0 0-6M10 2V4M10 16V18M2 10H4M16 10H18M4.3 4.3L5.8 5.8M14.2 14.2L15.7 15.7M4.3 15.7L5.8 14.2M14.2 5.8L15.7 4.3']];
const tgroups = $('#tgroups'), tbtns = $('#tbtns'); let curGroup = '';
function showGroup(g) { curGroup = g; $$('#tgroups button').forEach(b => b.classList.toggle('cur', b.dataset.g === g)); $$('#tbtns button').forEach(b => b.classList.toggle('ing', b.dataset.g === g)); tbtns.scrollLeft = 0; }
TOOLS.forEach(t => { if (t.length === 1) { const s = document.createElement('div'); s.className = 'sep'; s.textContent = t[0]; tbtns.appendChild(s); curGroup = t[0]; const c = document.createElement('button'); c.type = 'button'; c.textContent = t[0]; c.dataset.g = t[0]; c.onclick = () => showGroup(t[0]); tgroups.appendChild(c); return; }
  const b = document.createElement('button'); b.type = 'button'; b.title = t[0]; b.dataset.cmd = t[0].toLowerCase(); b.dataset.g = curGroup; b.setAttribute('aria-label', t[0]); b.innerHTML = `<svg viewBox="0 0 20 20" aria-hidden="true"><path d="${t[2]}"/></svg><span>${t[1]}</span>`; b.onclick = () => run(t[0]); tbtns.appendChild(b); });
showGroup('Draw');
function markTool() { $$('#tbtns button, #ribbtns button').forEach(b => b.classList.toggle('on', b.dataset.cmd === running)); syncSelbar(); }
const isPhone = () => innerWidth <= 820 || innerHeight <= 520;
addEventListener('resize', () => { if (isPhone() && !isMax()) maximize(av, true); });
// the page itself never zooms: pinching a toolbar used to enlarge it and push other buttons off screen
['gesturestart', 'gesturechange', 'gestureend'].forEach(t => document.addEventListener(t, e => e.preventDefault(), { passive: false }));
document.addEventListener('touchmove', e => { if (e.touches.length > 1 && !e.target.closest('#views')) e.preventDefault(); }, { passive: false });
// bar of actions for the current selection (phones have no Delete key and the side panel is closed)
const selbar = $('#selbar');
function syncSelbar() { const on = sel.size > 0 && !req && !running; selbar.classList.toggle('on', on); if (on) $('#selcount').textContent = sel.size + ' selected'; const fo = !!st.face && !req && !running; $('#facebar').classList.toggle('on', fo); if (fo) $('#facetxt').textContent = `Face ${fmt(st.face.u1 - st.face.u0)} × ${fmt(st.face.w1 - st.face.w0)}`; }
selbar.querySelectorAll('[data-c]').forEach(b => b.onclick = () => run(b.dataset.c));
$('#selprops').onclick = () => openTab('props'); $('#selnone').onclick = () => setSel([]);
selbar.addEventListener('pointerdown', e => e.stopPropagation());
function syncStatus() { $('#b-gum').classList.toggle('on', !!st.gumball); $('#b-planar').classList.toggle('on', st.planar !== false); $('#b-smart').classList.toggle('on', !!st.smart); $('#b-proj').classList.toggle('on', !!st.project); $('#b-dyn').classList.toggle('on', !!st.dyn); $('#b-selm').classList.toggle('on', !!st.selMenu); $('#b-hist').classList.toggle('on', !!st.history); $('#b-filter').classList.toggle('on', Object.values(st.filter).some(x => !x)); $('#b-gsnap').classList.toggle('on', st.gridSnap); $('#b-ortho').classList.toggle('on', st.ortho); $('#b-polar').classList.toggle('on', !!st.polar); $('#b-osnap').classList.toggle('on', st.osnap); $$('#status .sn').forEach(b => { b.classList.toggle('on', st.snaps[b.dataset.s]); b.style.opacity = st.osnap ? 1 : 0.45; }); if (typeof syncOsnap === 'function') syncOsnap(); }
$('#laybtn').onclick = () => openTab('layers'); $('#b-gum').onclick = () => gumMenu(); $('#b-hist').onclick = () => run('History'); $('#b-planar').onclick = () => run('Planar'); $('#b-smart').onclick = () => run('SmartTrack'); $('#b-proj').onclick = () => run('Project'); $('#b-dyn').onclick = () => run('DynamicInput'); $('#b-selm').onclick = () => run('SelectionMenu'); $('#b-filter').onclick = () => filterMenu();
$('#b-gsnap').onclick = () => toggle('gridSnap'); $('#b-ortho').onclick = () => toggle('ortho'); $('#b-polar').onclick = () => toggle('polar'); $('#b-osnap').onclick = () => toggle('osnap');
$$('#status .sn').forEach(b => b.onclick = () => { st.snaps[b.dataset.s] = !st.snaps[b.dataset.s]; syncStatus(); });
$('#dispsel').onchange = e => { av.display = e.target.value; draw(); };

let acI = 0, acMoved = false;
function hideAc() { acI = 0; acMoved = false; $('#ghost').textContent = ''; acEl.style.display = 'none'; acEl.textContent = ''; }
function showAc() { if (st.opt.autoCmd === false) return hideAc(); const t = cmdEl.value.trim().toLowerCase(); if (req || !t || /[\d,@<]/.test(t[0])) return hideAc(); const ua = st.opt.aliases[t.toUpperCase()], best = resolveCmd(ua ? macroClean(ua).split(/\s+/)[0] : t), rank = c => c.name.toLowerCase() === best ? 0 : 1, m = Object.values(CMD).filter(c => c.name.toLowerCase().startsWith(t) || (best && c.name.toLowerCase() === best && (ua || ALIAS[t]))).sort((a, b) => rank(a) - rank(b) || a.name.length - b.name.length || a.name.localeCompare(b.name)).slice(0, 14); if (!m.length) return hideAc();
  acEl.textContent = ''; acI = 0; acMoved = false; m.forEach(c => { const b = document.createElement('button'); b.type = 'button'; b.textContent = c.name; b.onmousedown = e => e.preventDefault(); b.onclick = () => { cmdEl.value = ''; hideAc(); run(c.name); if (isPhone() || matchMedia('(pointer: coarse)').matches) setTimeout(() => { if (!(req && req.kind === 'string')) cmdEl.blur(); }, 60); }; b.onmousemove = () => { acI = m.indexOf(c); acMoved = true; acMark(); }; b.setAttribute('role', 'option'); acEl.appendChild(b); }); acEl.setAttribute('role', 'listbox'); acEl.style.display = 'block'; acEl.scrollTop = 0; acMark(); }
// the rest of the highlighted command, shown in grey after what has been typed
function ghost() { const g = $('#ghost'), v = cmdEl.value, b = acEl.style.display === 'block' && acEl.children[acI]; if (!b || !v) { g.textContent = ''; return; } const cs = getComputedStyle(cmdEl); ['fontFamily', 'fontSize', 'fontWeight', 'fontStyle', 'letterSpacing', 'fontVariantNumeric'].forEach(k => { g.style[k] = cs[k]; }); g.style.padding = cs.padding; g.style.borderWidth = cs.borderTopWidth; const n = b.textContent, t = document.createElement('i'), r = document.createElement('b'), same = n.toLowerCase().startsWith(v.toLowerCase()); t.textContent = v; r.textContent = same ? n.slice(v.length) : '  ' + n; g.replaceChildren(t, r); }
function acFill() { const b = acEl.children[acI]; if (!b) return; cmdEl.value = b.textContent; acMoved = true; ghost(); }
function acMark() { ghost(); [...acEl.children].forEach((b, i) => { b.classList.toggle('on', i === acI); b.setAttribute('aria-selected', i === acI); }); }
cmdEl.addEventListener('input', () => { cmdHi = -1; showAc(); });
cmdEl.addEventListener('blur', () => setTimeout(hideAc, 150));
cmdEl.addEventListener('keydown', e => {
  if (e.key === 'Tab' && req && req.rect && !isNaN(parseLen(cmdEl.value)) && cmdEl.value.trim()) { e.preventDefault(); e.stopPropagation(); const val = cmdEl.value.trim(); cmdEl.value = ''; if (!dynMode()) return submit(val); const sb = toScreen(req.base, av), v = dynLast && dynReq === req && dynEl.style.display !== 'none' ? dynLast : { v: av, x: sb.x + 60, y: sb.y - 60 }, q = pointAt(v.v, v.x, v.y); if (q) dynShow(v.v, v.x, v.y, q.p); dyn1.value = val; dynLock.a = val; dyn1.classList.add('lock'); dyn2.focus(); dyn2.select(); return; }
  if (e.key.length === 1 && !e.ctrlKey && !e.metaKey && !e.altKey && !cmdEl.value && /[\d.\-]/.test(e.key) && dynMode() && dynEl.style.display !== 'none') { dyn1.value = ''; dyn1.focus(); return; }
  if (e.key === 'Enter' || (e.key === ' ' && !/\d/.test(cmdEl.value) && !(req && req.kind === 'string'))) { e.preventDefault(); if (e.key === 'Enter' && (isPhone() || matchMedia('(pointer: coarse)').matches)) setTimeout(() => { if (!(req && req.kind === 'string')) cmdEl.blur(); }, 60); let v = cmdEl.value; if (!req && acEl.firstChild && v.trim() && (acMoved || (!CMD[v.trim().toLowerCase()] && !ALIAS[v.trim().toLowerCase()] && !st.opt.aliases[v.trim().toUpperCase()]))) v = acEl.children[acI].textContent; cmdEl.value = ''; submit(v); }
  else if ((e.key === 'Tab' || (e.key === 'ArrowRight' && cmdEl.selectionStart === cmdEl.value.length)) && !req && acEl.firstChild && $('#ghost').textContent) { e.preventDefault(); e.stopPropagation(); acFill(); }
  else if ((e.key === 'ArrowUp' || e.key === 'ArrowDown') && !req && acEl.firstChild && cmdHi < 0) { e.stopPropagation(); e.preventDefault(); const n = acEl.children.length; acI = (acI + (e.key === 'ArrowDown' ? 1 : n - 1)) % n; acMoved = true; acMark(); acEl.children[acI].scrollIntoView({ block: 'nearest' }); }
  else if (e.key === 'Escape') { cmdEl.value = ''; cmdHi = -1; hideAc(); cancel(); if (!req && !running) setSel([]); }
  else if ((e.key === 'ArrowUp' || e.key === 'ArrowDown') && !req && cmdHist.length && (cmdEl.value || cmdHi >= 0)) { e.stopPropagation(); e.preventDefault(); cmdHi = e.key === 'ArrowUp' ? Math.max(0, (cmdHi < 0 ? cmdHist.length : cmdHi) - 1) : Math.min(cmdHist.length, (cmdHi < 0 ? cmdHist.length : cmdHi) + 1); cmdEl.value = cmdHist[cmdHi] || ''; hideAc(); }
});
document.addEventListener('keydown', e => {
  const tag = (e.target.tagName || '').toLowerCase(), typing = tag === 'input' || tag === 'textarea' || tag === 'select'; if (document.querySelector('dialog[open]')) return;
  if (/^F\d+$/.test(e.key) && !(e.key === 'F5' && !sed.hidden) && st.opt.fkeys[e.key] !== undefined) { e.preventDefault(); const tg = ({ ortho: 'ortho', polar: 'polar', snap: 'gridSnap', gridsnap: 'gridSnap', osnap: 'osnap' })[st.opt.fkeys[e.key].toLowerCase()]; if (tg) return toggle(tg); if (st.opt.fkeys[e.key]) submitMacro(st.opt.fkeys[e.key]); return; }
  if (e.key === 'F7') { e.preventDefault(); return run('Grid'); }
  if (e.key === 'F5' && !sed.hidden) { e.preventDefault(); return sedRun(); }
  if (e.key === 'F8') { e.preventDefault(); return toggle('ortho'); } if (e.key === 'F9') { e.preventDefault(); return toggle('gridSnap'); } if (e.key === 'F3') { e.preventDefault(); return toggle('osnap'); }
  if (e.key === 'Tab' && req && req.kind === 'point' && req.base && req.lastP && (e.target === cmdEl || !typing)) { e.preventDefault(); if (req.tab) { req.tab = null; log('Direction unlocked.'); } else { const d = req.lastP.clone().sub(req.base); if (d.length() > 1e-9) { req.tab = d.normalize(); log('Direction locked. Press Tab again to unlock.'); } } return; }
  if (typing && e.target !== cmdEl) return;
  if (/^Arrow/.test(e.key) && !cmdEl.value && !e.ctrlKey && !e.metaKey && !e.altKey) { e.preventDefault(); return arrowNav(e.key); }
  if ((e.ctrlKey || e.metaKey) && !e.shiftKey && e.key.toLowerCase() === 'o') { e.preventDefault(); return run('Open'); }
  if ((e.ctrlKey || e.metaKey) && !e.shiftKey && e.key.toLowerCase() === 'z') { e.preventDefault(); return run('Undo'); }
  if ((e.ctrlKey || e.metaKey) && (e.key.toLowerCase() === 'y' || (e.shiftKey && e.key.toLowerCase() === 'z'))) { e.preventDefault(); return run('Redo'); }
  if ((e.ctrlKey || e.metaKey) && e.key.toLowerCase() === 'a' && !cmdEl.value) { e.preventDefault(); return run('SelAll'); }
  if (e.target === cmdEl) { if ((e.key === 'Delete' || e.key === 'Backspace') && !cmdEl.value && !req && sel.size && e.key === 'Delete') run('Delete'); return; }
  if (e.key === 'Escape') { cancel(); if (!running) { setSel([]); if (st.grips.size) { st.grips.clear(); draw(); } } return; }
  if (e.key === 'Delete' && !req && sel.size) return run('Delete');
  if (e.key === 'Enter') { e.preventDefault(); return submit(''); }
  if (e.target === dyn1 || e.target === dyn2) return;
  if (e.key.length === 1 && !e.ctrlKey && !e.metaKey && !e.altKey) { if (dynMode() && dynEl.style.display !== 'none' && /[\d.\-]/.test(e.key) && !cmdEl.value) { dyn1.value = ''; dyn1.focus(); } else cmdEl.focus(); }
});

/* ---------- viewport pointer input ---------- */
const snapm = $('#snapm'), selbox = $('#selbox'), xh = $('#xh'), ptrs = new Map(), TOUCH_LIFT = 64; let drag = null;
const pos = (e, v) => { const r = v.el.getBoundingClientRect(); return { x: e.clientX - r.left, y: e.clientY - r.top }; };
function hover(v, x, y) {
  const ph = planeHit(v, x, y); if (ph) $('#coords').textContent = cpText(v, ph);
  if (!req || req.kind !== 'point') return; const r = pointAt(v, x, y); if (!r) return; req.lastP = r.p; dynShow(v, x, y, r.p); smartHover(r.snap ? r.snap.p : null);
  $('#coords').textContent = cpText(v, r.p);
  if (r.snap) { const s = toScreen(r.snap.p, v), R = viewsEl.getBoundingClientRect(), pr = v.el.getBoundingClientRect(); snapm.style.display = 'block'; snapm.style.left = (pr.left - R.left + s.x) + 'px'; snapm.style.top = (pr.top - R.top + s.y) + 'px'; snapm.lastChild.textContent = r.snap.kind; } else snapm.style.display = 'none';
  const L = req.preview ? req.preview(r.p) : []; if (req.base && !req.preview) L.push([req.base, r.p]); dynPlace(v, x, y, L);
  const tip = $('#tracktip'); (r.tlines || []).forEach(l => L.push(l)); if (r.track) { if (r.track.dir && req.base && !r.tlines) L.push([req.base, req.base.clone().addScaledVector(r.track.dir, 4000)]); const R = viewsEl.getBoundingClientRect(), pr = v.el.getBoundingClientRect(); tip.textContent = `${r.track.kind}: ${fmt(r.track.len)}${r.track.deg == null ? '' : ' < ' + r.track.deg + '°'}`; tip.style.left = (pr.left - R.left + x + 16) + 'px'; tip.style.top = (pr.top - R.top + y + 18) + 'px'; tip.style.display = 'block'; } else tip.style.display = 'none';
  setPreview(L);
}
function click(v, x, y, e, touch) {
  if (req && req.kind === 'point') { const r = pointAt(v, x, y); if (r) { log(`${req.prompt}: ${fmt(r.p.x)}, ${fmt(r.p.y)}, ${fmt(r.p.z)}`); answer({ pt: r.p }); } return; }
  if (req && req.kind === 'face') return answer({ v, x, y });
  if (req && (req.kind === 'number' || req.kind === 'string' || req.kind === 'option')) return;
  if (!req && e.ctrlKey && e.shiftKey) { const E = edgeAt(v, x, y, 7); if (E) { showEdges([E]); const R = v.el.getBoundingClientRect(), cx = R.left + x, cy = R.top + y; popup({ getBoundingClientRect: () => ({ left: cx, right: cx, top: cy, bottom: cy }) }, add => { [['Move edge', 'MoveEdge'], ['Fillet edge', 'FilletEdge'], ['Chamfer edge', 'ChamferEdge']].forEach(([t, c]) => add(t, () => { st.preEdge = E; run(c); })); add('Cancel', () => showEdges([])); }); return; } selectFace(faceAt(v, x, y)); return; }
  const cands = pickUnits(v, x, y, touch ? 20 : (+st.opt.pickTol || 9), touch).slice(0, 12), id = cands[0] || null, selMode = i => e.ctrlKey || e.metaKey ? 'remove' : (e.shiftKey || (req && req.kind === 'objects')) ? 'add' : (touch && sel.has(i) ? 'remove' : touch ? 'add' : null);
  if (st.selMenu && cands.length > 1) { pickMenu(v, x, y, cands, i => setSel([i], selMode(i))); return; }
  if (id) setSel([id], selMode(id)); else if (!e.shiftKey && !(req && req.kind === 'objects') && !(touch && req)) setSel([]);
}
// turning a flat view: carry on from the same direction and size as a parallel view, and keep drawing on the same plane
function freeView(v) { if (!v.ortho) return; const d = v.dir.clone().normalize(), size = v.size, cp = v.cp, grid = v.grid; v.cpKeep = true; setView(v, 'Perspective'); v.cp = cp; v.grid = grid; v.par = true; v.parAuto = true; v.dirv = v.upv = null; v.dist = size / (2 * Math.tan(16 * Math.PI / 180)); v.ph = Math.max(-1.5, Math.min(1.5, Math.asin(d.z))); v.th = Math.abs(d.z) > 0.99 ? -Math.PI / 2 : Math.atan2(d.y, d.x); }
// turning the view about the point under the cursor: that point stays where it is on the screen
function pivotAt(v, x, y) { zpiv = null; const p = zoomPivot(v, x, y); zpiv = null; return p; }
function orbitAbout(v, dx, dy, P, free) { if (!P) { if (free) freeView(v); return orbit(v, dx, dy); } updateCam(v); const a = P.clone().applyMatrix4(v.cam.matrixWorldInverse); if (free) freeView(v); orbit(v, dx, dy); updateCam(v); const d = P.clone().applyMatrix4(v.cam.matrixWorldInverse).sub(a); if (v.ortho || v.par) d.z = 0; d.applyMatrix3(new THREE.Matrix3().setFromMatrix4(v.cam.matrixWorld)); v.target.add(d); draw(); }
const pivEl = document.createElement('div'); pivEl.id = 'piv'; viewsEl.appendChild(pivEl); let pivT = 0;
function showPivot(v, x, y) { const R = viewsEl.getBoundingClientRect(), pr = v.el.getBoundingClientRect(); pivEl.style.left = pr.left - R.left + x + 'px'; pivEl.style.top = pr.top - R.top + y + 'px'; pivEl.style.display = 'block'; clearTimeout(pivT); pivT = setTimeout(() => { pivEl.style.display = 'none'; }, 500); }
function navigate(v, dx, dy, pan, P) {
  if (v.ortho || pan) { const s = v.ortho ? v.size / v.h : 2 * v.dist * Math.tan(16 * Math.PI / 180) / v.h; updateCam(v); const right = V().setFromMatrixColumn(v.cam.matrixWorld, 0), up = V().setFromMatrixColumn(v.cam.matrixWorld, 1); v.target.addScaledVector(right, -dx * s).addScaledVector(up, dy * s); }
  else return orbitAbout(v, dx * 0.008, dy * 0.008, P);
  draw();
}
// zooms about the point under the cursor, so that point stays put on the screen: the surface there, or else the depth of the view's centre
let zpiv = null, wpiv = null;
function zoomPivot(v, x, y) { if (zpiv && zpiv.v === v && Math.hypot(zpiv.x - x, zpiv.y - y) < 2 && performance.now() - zpiv.t < 400) { zpiv.t = performance.now(); return zpiv.p; }
  const R = ray(v, x, y), n = V().setFromMatrixColumn(v.cam.matrixWorld, 2); let p = R.intersectPlane(new THREE.Plane().setFromNormalAndCoplanarPoint(n, v.target), V());
  // what is under the cursor sets the depth: a face, else the nearest curve, point or scan point, else the construction plane. Without this, zooming creeps toward a spot in front of the work and never reaches it
  { const flat = v.ortho || v.par, o0 = R.origin.clone(), d0 = R.direction.clone(), ms = []; vis.forEach(z => { if (z.mesh && z.g.visible) ms.push(z.mesh); }); const h2 = rc.intersectObjects(ms, false)[0]; let near = null, bd = 28, nz = Infinity; const take = (q, d) => { const z = q.clone().sub(o0).dot(d0); if (h2 && z > h2.distance + 0.05) return; if (d < bd - 1 || (d < bd + 1 && z < nz)) { bd = Math.min(bd, d); nz = z; near = q; } };
    for (const o of doc.objects) { if (!shown(o)) continue; if (o.type === 'cloud') { const c = cloudNearest(o, v, x, y, bd); if (c) take(c.p, c.d); continue; } if (o.type === 'point') { const q = toScreen(T(o.p), v); if (q.z <= 1) take(T(o.p), Math.hypot(q.x - x, q.y - y)); continue; } eachSeg(o, v, (a, b, pa, pb) => { const r = segD(x, y, a, b); if (r.d < bd + 1 && r.d < 28) take(V((a.x + (b.x - a.x) * r.t) / v.w * 2 - 1, 1 - (a.y + (b.y - a.y) * r.t) / v.h * 2, a.z + (b.z - a.z) * r.t).unproject(v.cam), r.d); }); }
    if (near) p = near; else if (h2) p = h2.point.clone(); else { const c = planeHit(v, x, y), t = c ? c.sub(o0).dot(d0) : -1; if (t > 0 && (flat ? Math.abs(v.cp.n.dot(d0)) > 0.2 : t < v.dist * 8)) p = o0.clone().addScaledVector(d0, t); } } zpiv = { v, x, y, t: performance.now(), p }; return p; }
function zoom(v, f, x, y) { const k0 = v.ortho ? v.size : v.dist, k1 = Math.max(0.01, Math.min(1e7, k0 * f)); if (k1 === k0) return; const P = x != null ? zoomPivot(v, x, y) : null;
  if (v.ortho) v.size = k1; else v.dist = k1; if (P) v.target.sub(P).multiplyScalar(k1 / k0).add(P); draw(); }
views.forEach(v => {
  const el = v.el;
  el.querySelector('.vt').textContent = v.name + ' ▾'; el.querySelector('.vt').addEventListener('click', e => { e.stopPropagation(); setActive(v); viewMenu(v, e.currentTarget); });
  el.querySelector('.vt').addEventListener('pointerdown', e => e.stopPropagation());
  const zx = document.createElement('button'); zx.type = 'button'; zx.className = 'zx'; zx.textContent = 'Fit'; zx.setAttribute('aria-label', 'Zoom to fit everything'); zx.addEventListener('pointerdown', e => e.stopPropagation()); zx.addEventListener('click', e => { e.stopPropagation(); zoomExtents(); }); el.appendChild(zx);
  el.addEventListener('contextmenu', e => e.preventDefault());
  el.addEventListener('dblclick', e => { if (!req && !isPhone()) maximize(v, !isMax()); });
  el.addEventListener('wheel', e => { e.preventDefault(); const p = pos(e, v); if (e.shiftKey && !e.ctrlKey) { setActive(v); if (!wpiv || wpiv.v !== v || Math.hypot(wpiv.x - p.x, wpiv.y - p.y) > 2 || performance.now() - wpiv.t > 900) wpiv = { v, x: p.x, y: p.y, P: pivotAt(v, p.x, p.y) }; wpiv.t = performance.now(); showPivot(v, p.x, p.y); orbitAbout(v, Math.max(-150, Math.min(150, e.deltaY || e.deltaX)) / 100 * (+st.opt.rotStep || 5) * Math.PI / 180, 0, wpiv.P, true); return; } zoom(v, Math.pow(1 + Math.max(2, Math.min(200, +st.opt.zoomStep || 20)) / 100, (st.opt.wheelReverse ? -1 : 1) * Math.max(-3, Math.min(3, e.deltaY * (e.deltaMode === 1 ? 33 : 1) / 100))), p.x, p.y); }, { passive: false });
  el.addEventListener('pointerdown', e => {
    setActive(v); const p = pos(e, v); ptrs.set(e.pointerId, { x: e.clientX, y: e.clientY });
    try { el.setPointerCapture(e.pointerId); } catch (err) {}
    if (e.pointerType === 'touch') { if (ptrs.size === 2) { xh.style.display = 'none'; setPreview([]); const [a, b] = [...ptrs.values()]; drag = { v, mode: 'pinch', d: Math.hypot(a.x - b.x, a.y - b.y), cx: (a.x + b.x) / 2, cy: (a.y + b.y) / 2 }; } else drag = { v, mode: req && req.kind === 'point' ? (req.winTouch ? 'left' : 'tpoint') : 'touch', x0: p.x, y0: p.y, lx: e.clientX, ly: e.clientY, moved: false }; if (drag.mode === 'touch') { const d0 = drag; setTimeout(() => { if (drag === d0 && !d0.moved && !req && !running) { d0.moved = true; ctxMenu(v, d0.x0, d0.y0); } }, 550); } return; }
    if (e.button === 2 || e.button === 1) drag = { v, mode: 'nav', pan: e.shiftKey !== (e.button === 1), turn: e.button === 1 && e.shiftKey, lx: e.clientX, ly: e.clientY, moved: false };
    else if (e.button === 0) drag = { v, mode: 'left', x0: p.x, y0: p.y, moved: false, mvId: st.opt.dragMove && !req && !running ? pickObject(v, p.x, p.y, 7) : null };
  });
  el.addEventListener('pointermove', e => {
    const p = pos(e, v); if (ptrs.has(e.pointerId)) ptrs.set(e.pointerId, { x: e.clientX, y: e.clientY });
    if (!drag) { if (e.pointerType !== 'touch') { setActive(v); hover(v, p.x, p.y); } return; }
    const d = drag;
    if (d.mode === 'pinch' && ptrs.size >= 2) { const [a, b] = [...ptrs.values()], nd = Math.hypot(a.x - b.x, a.y - b.y), cx = (a.x + b.x) / 2, cy = (a.y + b.y) / 2; if (d.d > 0 && nd > 0) { const zr = d.v.el.getBoundingClientRect(); zoom(d.v, d.d / nd, cx - zr.left, cy - zr.top); } navigate(d.v, cx - d.cx, cy - d.cy, true); d.d = nd; d.cx = cx; d.cy = cy; return; }
    if (d.mode === 'tpoint') { if (!d.moved && Math.hypot(p.x - d.x0, p.y - d.y0) < 8) return; d.moved = true; const y = p.y - TOUCH_LIFT; hover(v, p.x, y); const R = viewsEl.getBoundingClientRect(), pr = el.getBoundingClientRect(); xh.style.display = 'block'; xh.style.left = (pr.left - R.left + p.x) + 'px'; xh.style.top = (pr.top - R.top + y) + 'px'; return; }
    if (d.mode === 'nav' || d.mode === 'touch') { const dx = e.clientX - d.lx, dy = e.clientY - d.ly; if (!d.moved && Math.hypot(p.x - (d.x0 ?? p.x), p.y - (d.y0 ?? p.y)) < (d.mode === 'touch' ? 8 : 0) ) return; if (Math.abs(dx) + Math.abs(dy) > 0) { if (d.mode === 'nav' && !d.moved && Math.abs(dx) + Math.abs(dy) < 3) return; d.moved = true; const spin = d.turn || (!d.pan && !d.v.ortho); if (spin && !d.piv) { d.sx = p.x - dx; d.sy = p.y - dy; d.piv = pivotAt(d.v, d.sx, d.sy); } if (spin) showPivot(d.v, d.sx, d.sy); if (d.turn) orbitAbout(d.v, dx * 0.008, dy * 0.008, d.piv, true); else navigate(d.v, dx, dy, d.pan, spin ? d.piv : null); d.lx = e.clientX; d.ly = e.clientY; } return; }
    if (d.mode === 'move') { dragMove(d, v, p, e); return; }
    if (d.mode === 'left') { if (!d.moved && Math.hypot(p.x - d.x0, p.y - d.y0) > 5 && !(req && ((req.kind === 'point' && !req.win) || req.kind === 'number'))) { d.moved = true; if (req && req.win) { setPreview([]); snapm.style.display = 'none'; $('#tracktip').style.display = 'none'; } }
      if (d.moved && d.mvId) { startDragMove(d, v, e); dragMove(d, v, p, e); return; }
      if (d.moved) { const R = viewsEl.getBoundingClientRect(), pr = el.getBoundingClientRect(), ox = pr.left - R.left, oy = pr.top - R.top; selbox.style.display = 'block'; selbox.classList.toggle('cross', p.x < d.x0 || !!(req && req.win)); selbox.dataset.t = req && req.win ? 'Trim' : p.x < d.x0 ? 'Touching' : 'Inside only'; selbox.style.left = ox + Math.min(p.x, d.x0) + 'px'; selbox.style.top = oy + Math.min(p.y, d.y0) + 'px'; selbox.style.width = Math.abs(p.x - d.x0) + 'px'; selbox.style.height = Math.abs(p.y - d.y0) + 'px'; }
      else hover(v, p.x, p.y); }
  });
  const up = e => {
    const p = pos(e, v), d = drag; ptrs.delete(e.pointerId); if (!d) return;
    if (d.mode === 'pinch') { if (ptrs.size < 2) drag = null; return; }
    drag = null;
    xh.style.display = 'none';
    if (d.mode === 'tpoint') { click(v, p.x, d.moved ? p.y - TOUCH_LIFT : p.y, e, true); return; }
    if (d.mode === 'touch') { if (!d.moved) click(v, p.x, p.y, e, true); return; }
    if (d.mode === 'nav') { if (!d.moved && e.button === 1) midPopup(v, p.x, p.y); if (!d.moved && e.button === 2) { if (!req && !running && pickObject(v, p.x, p.y, 8)) ctxMenu(v, p.x, p.y); else if (req || st.opt.rightClickRepeat !== false) submit(''); } return; }
    if (d.mode === 'move') { endDragMove(d); return; }
    if (d.mode === 'left') { selbox.style.display = 'none'; if (d.moved && req && req.win) answer({ win: [v, d.x0, d.y0, p.x, p.y] }); else if (d.moved) { const ids = windowPick(v, d.x0, d.y0, p.x, p.y, p.x < d.x0); setSel(ids, e.shiftKey || (req && req.kind === 'objects') ? 'add' : null); } else click(v, p.x, p.y, e, false); }
  };
  el.addEventListener('pointerup', up); el.addEventListener('pointercancel', e => { ptrs.delete(e.pointerId); drag = null; selbox.style.display = 'none'; xh.style.display = 'none'; });
});

/* ---------- desktop interface: menu bar, tabbed toolbars, osnap panel, viewport tabs ---------- */
const TI = {}; TOOLS.forEach(t => { if (t.length > 1) TI[t[0]] = t[2]; });
const cubeIc = (f, back) => { const F = { t: 'M3 7L10 3L17 7L10 11Z', l: 'M3 7V14L10 18V11Z', r: 'M17 7V14L10 18V11Z' }; return `<path class="hi${back ? ' bk' : ''}" d="${F[f]}"/><path d="M3 7L10 3L17 7V14L10 18L3 14ZM3 7L10 11L17 7M10 11V18"/>`; };
Object.assign(TI, { New: 'M5 2H12L16 6V18H5ZM12 2V6H16', SelAll: 'M3 3H17V17H3ZM6 10L9 13L14 7', SelNone: 'M3 3H17V17H3ZM7 7L13 13M13 7L7 13', Invert: 'M3 3H12V12H3ZM8 8H17V17H8ZM12 8L8 12', SelCrv: 'M2 14C6 2 10 16 14 6M12 11V18L14 16L17 18', SelPt: 'M6 5h.01M11 8h.01M5 11h.01M12 11V18L14 16L17 18', SelSolid: 'M2 5L7 2L12 5V10L7 13L2 10ZM2 5L7 8L12 5M7 8V13M13 11V18L15 16L18 18', SelLast: 'M3 10A7 7 0 1 1 10 17M10 6V10L13 12M3 10L1 8M3 10L6 9', Ungroup: 'M2 2H9V9H2ZM11 11H18V18H11ZM11 5H15V9M5 11V15H9', Area: 'M3 5L12 3L17 9L14 16L5 15ZM8 7V12M11 6V13', Length: 'M3 13C6 4 12 16 17 6M3 17H17M3 16V18M17 16V18', Distance: 'M3 10H17M3 6V14M17 6V14M6 8L3 10L6 12M14 8L17 10L14 12', Angle: 'M3 16H17M3 16L13 4M9 16A7 7 0 0 0 7.5 11', Grid: 'M3 3H17V17H3ZM3 7.7H17M3 12.3H17M7.7 3V17M12.3 3V17', Layer: 'M10 3L18 7L10 11L2 7ZM3 10.5L10 14L17 10.5M3 13.5L10 17L17 13.5', ChangeLayer: 'M9 3L16 6.5L9 10L2 6.5ZM3 10L9 13L12 11.5M14 11V18M11 15L14 18L17 15', DimStyle: 'M3 5V12M17 5V12M3 8H17M4 17H9M12 17H16M12 14V17', Gumball: 'M10 10V3M10 3L8 5M10 3L12 5M10 10H17M17 10L15 8M17 10L15 12M10 10L5 15M6 6A6 6 0 0 0 4 11', Projection: 'M2 6H9V15H2ZM9 6L17 3V12L9 15', Shaded: 'M10 3a7 7 0 1 0 0 14a7 7 0 1 0 0-14M6 14L14 6M9 16L16 9', Wireframe: 'M10 3a7 7 0 1 0 0 14a7 7 0 1 0 0-14M3 10H17M10 3V17M5 5C8 8 12 8 15 5', Ghosted: 'M10 3a7 7 0 1 0 0 14a7 7 0 1 0 0-14M6 10h.01M10 7h.01M14 10h.01M10 13h.01', PointCloud: 'M4 13h.01M7 9h.01M10 12h.01M13 7h.01M16 10h.01M6 16h.01M12 16h.01M9 5h.01M15 14h.01', ImportPointCloud: 'M4 13h.01M7 16h.01M11 14h.01M15 16h.01M5 9h.01M15 11h.01M10 2V10M7 7L10 10L13 7', PointCloudContents: 'M4 6h.01M7 9h.01M4 12h.01M11 6H17M11 10H17M11 14H17', PointCloudCrop: 'M6 2V14H18M2 6H14V18M9 9h.01M11 11h.01', PointCloudSection: 'M3 10H17M5 5h.01M10 4h.01M15 6h.01M6 15h.01M12 16h.01M3 8V12M17 8V12', PointCloudReduce: 'M4 5h.01M7 5h.01M4 8h.01M7 8h.01M13 13h.01M17 17h.01M9 10L13 10M11 8L13 10L11 12', PointCloudColor: 'M5 16h.01M10 16h.01M15 16h.01M5 10h.01M10 10h.01M15 10h.01M5 4h.01M10 4h.01M15 4h.01', SelectionFilter: 'M3 4H17L12 10V16L8 14V10Z', CommandHistory: 'M3 4H17V16H3ZM6 8L8 10L6 12M10 12H14', Array: 'M2 2H6V6H2ZM8 2H12V6H8ZM14 2H18V6H14ZM2 8H6V12H2ZM8 8H12V12H8ZM14 8H18V12H14Z', Properties: 'M10 3a7 7 0 1 0 0 14a7 7 0 1 0 0-14M10 9V14M10 6h.01', Open: TI.Import,
  ViewTop: cubeIc('t'), ViewFront: cubeIc('l'), ViewRight: cubeIc('r'), ViewBottom: cubeIc('t', 1), ViewBack: cubeIc('r', 1), ViewLeft: cubeIc('l', 1), ViewPerspective: '<path d="M2 15L7 5H13L18 15ZM4.5 10H15.5M10 5V15"/>' });
Object.assign(TI, { Open: 'M2 16V4H8L10 6H16V9M2 16L5 9H19L16 16Z', Save: 'M3 3H14L17 6V17H3ZM6 3V8H13V3M6 17V11H14V17', SaveAs: 'M3 3H12L15 6V9M3 3V16H8M5 3V7H11V3M10 17L11 14L16 9L18 11L13 16Z', Export: 'M11 4H4V17H16V11M9 11L17 3M12 3H17V8' });
const icSvg = k => { const p = TI[k] || 'M4 4H16V16H4Z'; return `<svg viewBox="0 0 20 20" aria-hidden="true">${p[0] === '<' ? p : `<path d="${p}"/>`}</svg>`; };
const FILLED = new Set(['Box', 'Cylinder', 'ExtrudeCrv', 'Sphere', 'BooleanUnion', 'BooleanDifference', 'BooleanIntersection', 'Cabinet', 'FilletEdge', 'ChamferEdge', 'SelSolid']);
$$('#tbtns button').forEach(b => { if (FILLED.has(b.title)) b.classList.add('solid'); });
const RIBBON = { Standard: ['New', 'Open', 'Save', '|', 'Import', 'SaveAs', 'Export3dm', '|', 'Undo', 'Redo', 'Delete', '|', 'Move', 'Copy', 'Rotate', 'Scale', '|', 'ZoomExtents', 'Zoom', 'ZoomSelected', '4View', '|', 'Hide', 'Show', 'Lock', 'Unlock', '|', 'Layer', 'Properties', 'Options', '|', 'Cabinet', 'ScriptEditor'],
  CPlanes: ['CPlane', 'Grid', 'Gumball', '|', 'ViewTop', 'ViewFront', 'ViewRight'], 'Set View': ['ViewTop', 'ViewBottom', 'ViewLeft', 'ViewRight', 'ViewFront', 'ViewBack', 'ViewPerspective', '|', 'Projection', 'NamedView', '|', 'ZoomExtents', 'Zoom', 'ZoomSelected'], Display: ['Wireframe', 'Shaded', 'Ghosted', '|', 'Projection', 'ClippingPlane', 'Grid'],
  Select: ['SelAll', 'SelNone', 'Invert', '|', 'SelCrv', 'SelPt', 'SelSolid', 'SelLast', 'SelFace', '|', 'SelectionFilter', 'ChangeLayer', 'Group', 'Ungroup'], 'Viewport Layout': ['4View', 'NamedView', 'Projection', '|', 'Layout'], Visibility: ['Hide', 'Show', 'Isolate', '|', 'Lock', 'Unlock'],
  Transform: ['Move', 'Copy', 'Rotate', 'Scale', 'ScaleNU', 'Mirror', '|', 'Array', 'ArrayPolar', '|', 'Group', 'Ungroup', 'Gumball'], 'Curve Tools': ['Line', 'Polyline', 'Curve', 'InterpCrv', '|', 'Fillet', 'Chamfer', 'Offset', 'BlendCrv', 'Extend', 'Trim', 'Split', 'Join', 'Explode', '|', 'Rebuild', 'PointsOn', 'PointsOff', '|', 'Length', 'Area'],
  'Surface Tools': ['ExtrudeCrv', 'Revolve', 'Loft', 'Sweep1'], 'Solid Tools': ['Box', 'Cylinder', 'Sphere', 'ExtrudeCrv', '|', 'BooleanUnion', 'BooleanDifference', 'BooleanIntersection', '|', 'Hole', 'MakeHole', '|', 'FilletEdge', 'ChamferEdge', 'MoveEdge', 'SelFace'], 'Point Cloud': ['ImportPointCloud', '|', 'PointCloud', 'PointCloudContents', '|', 'PointCloudCrop', 'PointCloudSection', 'PointCloudReduce', 'PointCloudColor'],
  Drafting: ['Dim', 'DimAligned', 'DimAngle', 'DimRadius', 'DimDiameter', 'DimFace', '|', 'Leader', 'Text', 'Hatch', '|', 'DimStyle', 'Layout', '|', 'Distance', 'Angle'], Millwork: ['Cabinet', 'PartList', '|', 'DimFace', 'Hole', 'MakeHole', '|', 'Layout', 'ExportDXF', 'ScriptEditor'] };
TI.ExportDXF = 'M4 2H12L16 6V18H4ZM7 14V9H9A2.5 2.5 0 0 1 9 14Z';
const NICE = { ImportPointCloud: 'Import point cloud', Save: 'Save', SaveAs: 'Save as…', Export: 'Export selected…', ExportDXF: 'Save for AutoCAD (dxf)', ExportSTEP: 'Save as STEP', ExportSTL: 'Save as STL', ExportOBJ: 'Save as OBJ', Open: 'Open…', Import: 'Import into this drawing…', Export3dm: 'Save as Rhino file (3dm)', ExtrudeCrv: 'Extrude curve', InterpCrv: 'Interpolated curve', BlendCrv: 'Blend curves', ScaleNU: 'Scale one direction', MakeHole: 'Cut out', '4View': 'One or four viewports', ZoomExtents: 'Zoom extents', Zoom: 'Zoom window', ZoomSelected: 'Zoom selected', SelAll: 'Select all', SelNone: 'Select none', SelCrv: 'Select curves', SelPt: 'Select points', SelSolid: 'Select solids', SelLast: 'Select last created', SelFace: 'Select face', PointsOn: 'Edit points on', PointsOff: 'Edit points off', PartList: 'Parts list', Sweep1: 'Sweep along one rail', Dim: 'Linear dimension', ExportDXF: 'Export DXF', ExportSTL: 'Export STL', ExportSTEP: 'Export STEP', CPlane: 'Construction plane', Projection: 'Parallel or perspective' };
const nice = c => NICE[c] || c.replace(/^View(?=[A-Z])/, 'View ').replace(/([a-z])([A-Z])/g, (m, a, b) => a + ' ' + b.toLowerCase());
let ribTab = 'Standard'; try { ribTab = localStorage.getItem('amario-cad-ribbon') || 'Standard'; } catch (e) {} if (!RIBBON[ribTab]) ribTab = 'Standard';
function drawRibbon() { const tb = $('#ribtabs'), bt = $('#ribbtns'); tb.textContent = ''; bt.textContent = ''; Object.keys(RIBBON).forEach(k => { const b = document.createElement('button'); b.type = 'button'; b.textContent = k; b.setAttribute('aria-pressed', k === ribTab); if (k === ribTab) b.className = 'on'; b.onclick = () => { ribTab = k; try { localStorage.setItem('amario-cad-ribbon', k); } catch (e) {} drawRibbon(); }; tb.appendChild(b); });
  RIBBON[ribTab].forEach(c => { if (c === '|') { const s = document.createElement('i'); bt.appendChild(s); return; } const b = document.createElement('button'); b.type = 'button'; b.title = nice(c); b.setAttribute('aria-label', nice(c)); b.dataset.cmd = c.toLowerCase(); if (FILLED.has(c)) b.className = 'solid'; b.innerHTML = icSvg(c); b.onclick = () => run(c); bt.appendChild(b); }); }
const MENUS = { File: ['New', 'Open', '|', 'Import', 'ImportPointCloud', '|', 'Save', 'SaveAs', 'Export', '|', 'Export3dm', 'ExportDXF', 'ExportSTEP', 'ExportSTL', 'ExportOBJ', '|', 'Layout', '|', 'Options'], Edit: ['Undo', 'Redo', '|', 'Delete', 'Trim', 'Split', 'Join', 'Explode', 'Group', 'Ungroup', '|', 'SelAll', 'SelNone', 'Invert', 'SelCrv', 'SelPt', 'SelSolid', '|', 'ChangeLayer', 'Properties'],
  View: ['ZoomExtents', 'Zoom', 'ZoomSelected', '|', 'ViewTop', 'ViewBottom', 'ViewLeft', 'ViewRight', 'ViewFront', 'ViewBack', 'ViewPerspective', '|', 'Projection', 'NamedView', 'CPlane', 'ClippingPlane', '4View', 'Grid'], Curve: ['Point', 'Line', 'Polyline', 'Rectangle', 'Polygon', 'Circle', 'Arc', 'Arc3Pt', 'Ellipse', '|', 'Curve', 'InterpCrv', 'BlendCrv', 'Rebuild', '|', 'Fillet', 'Chamfer', 'Offset', 'Extend', 'PointsOn', 'PointsOff'],
  Surface: ['ExtrudeCrv', 'Revolve', 'Loft', 'Sweep1'], Solid: ['Box', 'Cylinder', 'Sphere', 'ExtrudeCrv', '|', 'BooleanUnion', 'BooleanDifference', 'BooleanIntersection', '|', 'FilletEdge', 'ChamferEdge', 'MoveEdge', '|', 'Hole', 'MakeHole'], Millwork: ['Cabinet', 'PartList', 'DimFace'], Drafting: ['Dim', 'DimAligned', 'DimAngle', 'DimRadius', 'DimDiameter', 'DimFace', '|', 'Leader', 'Text', 'Hatch', '|', 'DimStyle', 'Layout'],
  Transform: ['Move', 'Copy', 'Rotate', 'Scale', 'ScaleNU', 'Mirror', '|', 'Array', 'ArrayPolar', '|', 'Gumball'], Tools: ['ScriptEditor', 'RunPythonScript', '|', 'SelectionFilter', 'SelectionMenu', 'SmartTrack', 'History', 'DynamicInput', '|', 'ImportPointCloud', 'PointCloud', 'PointCloudCrop', 'PointCloudSection', 'PointCloudReduce', 'PointCloudColor', '|', 'CommandHistory', 'Options'], Analyze: ['Distance', 'Length', 'Angle', 'Area', 'PointCloudContents'], Panels: ['Properties', 'Layer', 'PartList', '|', 'Panels'], Help: ['MouseAndKeys', 'CommandList'] };
const menubar = $('#menubar'), menuNames = Object.keys(MENUS);
function openMenu(b, k) { menubar.querySelectorAll('.open').forEach(x => x.classList.remove('open')); b.classList.add('open'); popup(b, (add, sep) => MENUS[k].forEach(c => c === '|' ? sep('') : add(nice(c), () => run(c)))); }
menuNames.forEach(k => { const b = document.createElement('button'); b.type = 'button'; b.textContent = k; b.setAttribute('aria-haspopup', 'true'); b.onclick = () => { if (b.classList.contains('open') && !vmenu.hidden) { vmenu.hidden = true; return; } openMenu(b, k); }; b.onpointerenter = () => { if (!vmenu.hidden && menubar.querySelector('.open') && !b.classList.contains('open')) openMenu(b, k); }; menubar.insertBefore(b, $('#apptitle')); });
new MutationObserver(() => { if (vmenu.hidden) menubar.querySelectorAll('.open').forEach(x => x.classList.remove('open')); }).observe(vmenu, { attributes: true, attributeFilter: ['hidden'] });
const MOUSE_HELP = [['Left click', 'Select, or place a point during a command'], ['Drag left to right / right to left', 'Select what is inside the box / what it crosses'], ['M, then Enter', 'Move the selected objects. Dragging an object does not move it.'], ['Right-drag', 'Orbit the Perspective view, pan the flat views'], ['Shift + right-drag, or drag with the wheel pressed', 'Pan'], ['Shift + drag with the wheel pressed', 'Rotate any view'], ['Roll the wheel', 'Zoom'], ['Shift + roll the wheel', 'Turn the view left or right'], ['Right-click or Enter', 'Repeat the last command, or finish a step'], ['Ctrl + Shift + click', 'Select one face or edge of a solid'], ['Double-click a view', 'Switch between one and four viewports'], ['Esc', 'Cancel'], ['F7 / F8 / F9 / F10', 'Grid / Ortho / Grid snap / Polar'], ['F6 / F11', 'Edit points on / off'], ['Ctrl + 1 / Ctrl + 2', 'Open or close Properties / Layers'], ['VT VB VF VBA VR VL VP', 'Turn the view and its construction plane'], ['SV', 'Swap the view between shaded and wireframe'], ['Up / Down while typing a command', 'Choose from the list, then Enter. Tab fills it in.'], ['Touch', 'Tap to select. One finger orbits, two fingers zoom. Hold for a menu.']];
const helpDlg = document.createElement('dialog'); helpDlg.id = 'helpdlg'; helpDlg.innerHTML = '<h2></h2><div id="helpbody"></div><div class="btns"><button type="button" class="btn pri">Close</button></div>'; document.body.appendChild(helpDlg); helpDlg.querySelector('button').onclick = () => helpDlg.close();
function showHelp(title, rows) { helpDlg.querySelector('h2').textContent = title; const b = $('#helpbody'); b.textContent = ''; const dl = document.createElement('dl'); rows.forEach(([a, t]) => { const x = document.createElement('dt'), y = document.createElement('dd'); x.textContent = a; y.textContent = t; dl.append(x, y); }); b.appendChild(dl); helpDlg.showModal(); }
def('MouseAndKeys', async () => showHelp('Mouse and keys', MOUSE_HELP)); CMD.mouseandkeys.quiet = true; NICE.MouseAndKeys = 'Mouse and keys';
def('CommandList', async () => showHelp('Commands', Object.values(CMD).map(c => { const al = Object.keys(ALIAS).filter(a => ALIAS[a] === c.name.toLowerCase()).slice(0, 4); return [c.name, al.length ? 'Also: ' + al.join(', ') : '']; }).sort((a, b) => a[0].localeCompare(b[0])))); CMD.commandlist.quiet = true; NICE.CommandList = 'All commands';
// osnap panel
const osRows = [['End', 'End'], ['Near', 'Near'], ['Point', 'Point'], ['Mid', 'Mid'], ['Cen', 'Cen'], ['Int', 'Int'], ['Perp', 'Perp'], ['Tan', 'Tan'], ['Quad', 'Quad'], ['Origin', 'Origin'], ['_project', 'Project'], ['_disable', 'Disable']];
osRows.forEach(([k, t]) => { const l = document.createElement('label'), c = document.createElement('input'); c.type = 'checkbox'; c.dataset.k = k; c.onchange = () => { if (k === '_project') run('Project'); else if (k === '_disable') toggle('osnap'); else { st.snaps[k] = c.checked; syncStatus(); } }; l.append(c, t); $('#osnaps').appendChild(l); });
$('#osgear').onclick = () => { optPage = 'Object Snaps'; openOptions(); }; $('#osfilter').onclick = () => run('SelectionFilter');
function syncOsnap() { $$('#osnaps input').forEach(c => { const k = c.dataset.k; c.checked = k === '_project' ? !!st.project : k === '_disable' ? !st.osnap : !!st.snaps[k]; c.parentNode.classList.toggle('dim', !st.osnap && k[0] !== '_'); }); }
// viewport tabs
function syncViewTabs() { const el = $('#viewtabs'); if (!el) return; el.textContent = ''; [1, 0, 2, 3].forEach(i => { const v = views[i], b = document.createElement('button'); b.type = 'button'; b.textContent = v.name; if (v === av) b.className = 'on'; b.onclick = () => { if (v === av) return; if (isMax()) maximize(v, true); else setActive(v); requestAnimationFrame(() => { const r = v.el.getBoundingClientRect(); v.w = r.width; v.h = r.height; zoomExtents(null, null, v); }); }; el.appendChild(b); }); const f = document.createElement('button'); f.type = 'button'; f.className = 'four' + (isMax() ? '' : ' on'); f.title = isMax() ? 'Show four viewports' : 'Show one viewport'; f.setAttribute('aria-label', f.title); f.innerHTML = icSvg('4View'); f.onclick = () => maximize(av, !isMax()); el.appendChild(f); $('#apptitle').textContent = 'Amario Millwork CAD  –  ' + av.name; }
// world axes in the corner of each view
views.forEach(v => { const s = document.createElementNS('http://www.w3.org/2000/svg', 'svg'); s.setAttribute('class', 'axic'); s.setAttribute('viewBox', '-30 -30 60 60'); s.setAttribute('aria-hidden', 'true'); s.innerHTML = '<line/><line/><line/><text>x</text><text>y</text><text>z</text>'; v.el.appendChild(s); v.axic = s; });
function drawAxes() { views.forEach(v => { if (!v.axic) return; const e = v.cam.matrixWorldInverse.elements, L = v.axic.children; [[e[0], e[1]], [e[4], e[5]], [e[8], e[9]]].forEach(([x, y], i) => { const show = Math.hypot(x, y) > 0.08; L[i].setAttribute('x2', (x * 19).toFixed(1)); L[i].setAttribute('y2', (-y * 19).toFixed(1)); L[i + 3].setAttribute('x', (x * 25).toFixed(1)); L[i + 3].setAttribute('y', (-y * 25 + 3).toFixed(1)); L[i + 3].style.display = show ? '' : 'none'; }); }); }
// UCS icon: marks 0,0,0 of the view's construction plane and turns with it. A small mark stays at the world origin when the plane is somewhere else. When the origin is out of view it waits at the edge of the view and points toward it
views.forEach(v => { const s = document.createElementNS('http://www.w3.org/2000/svg', 'svg'); s.setAttribute('class', 'ucs'); s.setAttribute('role', 'img'); s.setAttribute('aria-label', 'Construction plane origin 0,0,0'); s.innerHTML = '<g class="at"><rect x="-5" y="-5" width="10" height="10"/><g class="x"><path/><text>X</text></g><g class="y"><path/><text>Y</text></g><g class="z"><path/><text>Z</text></g><text class="o" x="8" y="20">0,0,0</text></g><g class="off"><path d="M-7 -8L9 0L-7 8Z"/><text class="o">0,0,0</text></g><g class="w0"><circle r="4"/><path d="M-8 0H8M0 -8V8"/><text class="o" x="9" y="-6">World 0</text></g>'; v.el.appendChild(s); v.ucs = s; });
const cpText = (v, p) => { const q = p.clone().sub(v.cp.o || ZERO); return `x ${fmt(q.dot(v.cp.x))}  y ${fmt(q.dot(v.cp.y))}  z ${fmt(q.dot(v.cp.n))}`; };
function drawUcs() { views.forEach(v => { if (!v.ucs || v.w < 3) return; const O = v.cp.o || ZERO, c = O.clone().applyMatrix4(v.cam.matrixWorldInverse), behind = !v.cam.isOrthographicCamera && c.z > -v.cam.near, p = toScreen(O, v), [at, off, w0] = v.ucs.children, m = 22, inside = !behind && p.x >= m && p.x <= v.w - m && p.y >= m && p.y <= v.h - m; at.style.display = inside ? '' : 'none'; off.style.display = inside ? 'none' : ''; { const z = V().applyMatrix4(v.cam.matrixWorldInverse), q = toScreen(ZERO, v), on = O.lengthSq() > 1e-8 && (v.cam.isOrthographicCamera || z.z < -v.cam.near) && Math.hypot(q.x - p.x, q.y - p.y) > 12; w0.style.display = on ? '' : 'none'; if (on) w0.setAttribute('transform', `translate(${q.x.toFixed(1)} ${q.y.toFixed(1)})`); }
  if (inside) { at.setAttribute('transform', `translate(${p.x.toFixed(1)} ${p.y.toFixed(1)})`); [v.cp.x, v.cp.y, v.cp.n].forEach((d, i) => { const q = d.clone().transformDirection(v.cam.matrixWorldInverse), x = q.x, y = -q.y, g = at.children[i + 1], L = Math.hypot(x, y); g.style.display = L > 0.12 ? '' : 'none'; if (L <= 0.12) return; const X = x * 48, Y = y * 48, ux = x / L, uy = y / L; g.firstChild.setAttribute('d', `M0 0L${X.toFixed(1)} ${Y.toFixed(1)}M${(X - ux * 8 - uy * 4).toFixed(1)} ${(Y - uy * 8 + ux * 4).toFixed(1)}L${X.toFixed(1)} ${Y.toFixed(1)}L${(X - ux * 8 + uy * 4).toFixed(1)} ${(Y - uy * 8 - ux * 4).toFixed(1)}`); g.lastChild.setAttribute('x', (X + ux * 10).toFixed(1)); g.lastChild.setAttribute('y', (Y + uy * 10 + 4).toFixed(1)); }); }
  else { const cx = v.w / 2, cy = v.h / 2; let dx = behind ? c.x : p.x - cx, dy = behind ? -c.y : p.y - cy; if (Math.hypot(dx, dy) < 1e-6) dy = 1; const k = Math.min((cx - m) / Math.max(Math.abs(dx), 1e-6), (cy - m) / Math.max(Math.abs(dy), 1e-6)), t = off.lastChild; let x = cx + dx * k, y = cy + dy * k; if (v.w > 220) { if (x > v.w - 100 && y < 100) { if (cx + dx * k >= v.w - m - 1) y = 104; else x = v.w - 104; } if (x < 130 && y < 44) y = 48; if (x < 84 && y > v.h - 84) { if (y >= v.h - m - 1) x = 88; else y = v.h - 88; } } off.setAttribute('transform', `translate(${x.toFixed(1)} ${y.toFixed(1)})`); off.firstChild.setAttribute('transform', `rotate(${(Math.atan2(dy, dx) * 180 / Math.PI).toFixed(1)})`); t.setAttribute('text-anchor', x > cx ? 'end' : 'start'); t.setAttribute('x', x > cx ? -15 : 15); t.setAttribute('y', y > cy ? -8 : 16); } }); }
// Ctrl+1 Properties, Ctrl+2 Layers: open, switch, or close
function panelKey(t) { const shown2 = isPhone() ? $('#side').classList.contains('open') : st.dock.side !== 'none', on = shown2 && $('#tabs button.on') && $('#tabs button.on').dataset.tab === t; if (!on) return openTab(t); if (isPhone()) $('#side').classList.remove('open'); else { st.dockBack = st.dock.side; applyDock({ side: 'none', w: st.dock.w }); } }
addEventListener('keydown', e => { if (!(e.ctrlKey || e.metaKey) || e.shiftKey || e.altKey || document.querySelector('dialog[open]')) return; const t = ({ Digit1: 'props', Digit2: 'layers', Numpad1: 'props', Numpad2: 'layers' })[e.code]; if (!t) return; e.preventDefault(); e.stopPropagation(); panelKey(t); }, true);
// viewport properties, shown when nothing is selected
const camDir = v => V().setFromMatrixColumn(v.cam.matrixWorld, 2), camAt = v => v.target.clone().addScaledVector(camDir(v), v.ortho ? 100 : v.dist), num3 = x => String(Math.round(x * 1000) / 1000);
function viewPropsHTML() { const v = av, ro = v.ortho ? ' readonly' : '', f = (id, l, r) => `<div class="row"><label for="${id}">${l}</label><input type="text" id="${id}"${r || ''}></div>`, sel2 = (id, l, items, cur) => `<div class="row"><label for="${id}">${l}</label><select id="${id}">${items.map(([k, t]) => `<option value="${k}"${k === cur ? ' selected' : ''}>${t}</option>`).join('')}</select></div>`;
  return `<h3>Viewport</h3><div class="row"><label>Title</label><output id="vp-t"></output></div><div class="row"><label>Width</label><output id="vp-w"></output></div><div class="row"><label>Height</label><output id="vp-h"></output></div>` + sel2('vp-p', 'Projection', v.ortho ? [['flat', 'Parallel']] : [['per', 'Perspective'], ['par', 'Parallel']], v.ortho ? 'flat' : v.par ? 'par' : 'per') + sel2('vp-d', 'Display mode', [['wireframe', 'Wireframe'], ['shaded', 'Shaded'], ['rendered', 'Rendered'], ['ghosted', 'Ghosted'], ['xray', 'X-Ray'], ['technical', 'Technical']], v.display) +
    `<h3>Camera</h3>` + f('vp-cx', 'X location', ro) + f('vp-cy', 'Y location', ro) + f('vp-cz', 'Z location', ro) + f('vp-di', 'Distance to target', ro) + `<h3>Target</h3>` + f('vp-tx', 'X target') + f('vp-ty', 'Y target') + f('vp-tz', 'Z target'); }
function syncViewProps() { if (!$('#vp-t')) return; const v = av, c = camAt(v), set = (id, x) => { const e = $(id); if (e && document.activeElement !== e) { if (e.tagName === 'OUTPUT') e.textContent = x; else e.value = x; } }; set('#vp-t', v.name); set('#vp-w', Math.round(v.w)); set('#vp-h', Math.round(v.h)); set('#vp-cx', num3(c.x)); set('#vp-cy', num3(c.y)); set('#vp-cz', num3(c.z)); set('#vp-di', v.ortho ? '' : num3(v.dist)); set('#vp-tx', num3(v.target.x)); set('#vp-ty', num3(v.target.y)); set('#vp-tz', num3(v.target.z)); }
function wireViewProps() { const v = av, on = (id, fn) => { $(id).onchange = e => { const x = e.target.value.trim(), n = /^-/.test(x) ? -parseLen(x.slice(1)) : parseLen(x); if (!isNaN(n)) fn(n); e.target.blur(); draw(); syncViewProps(); }; }; $('#vp-p').onchange = e => { v.par = e.target.value === 'par'; v.parAuto = false; draw(); }; $('#vp-d').onchange = e => { v.display = e.target.value; $('#dispsel').value = v.display; draw(); };
  ['x', 'y', 'z'].forEach(a => { on('#vp-t' + a, n => { v.target[a] = n; }); if (!v.ortho) on('#vp-c' + a, n => { const p = camAt(v); p[a] = n; const d = p.sub(v.target), L = d.length(); if (L < 1) return; v.dirv = v.upv = null; v.dist = L; v.ph = Math.max(-1.5, Math.min(1.5, Math.asin(d.z / L))); v.th = Math.atan2(d.y, d.x); }); }); if (!v.ortho) on('#vp-di', n => { if (n > 1) v.dist = n; }); syncViewProps(); }
function sideTitle() { const t = ($('#tabs button.on') || {}).dataset; $('#sidetitle').textContent = !t ? '' : t.tab === 'props' ? 'Properties: ' + (sel.size ? 'Object' : 'Viewport') : ({ layers: 'Layers', parts: 'Parts', python: 'Python scripts' })[t.tab]; }
$('#cplbtn').onclick = () => run('CPlane'); $('#lefttog').onclick = () => { $('#main').classList.toggle('notools'); resize(); };
drawRibbon();
// every short built-in alias goes on the Aliases page once. After that the list belongs to the user: what they change or remove stays that way
{ const short = Object.keys(ALIAS).filter(k => k.length <= 4 && !CMD[k]), O = st.opt, seen = new Set(String(O.aliasSeen || '').split(' ')); short.forEach(k => { const K = k.toUpperCase(), nm = CMD[ALIAS[k]].name; if (OPT_DEF.aliases[K] === undefined) OPT_DEF.aliases[K] = nm; if (!seen.has(K) && O.aliases[K] === undefined) O.aliases[K] = nm; delete ALIAS[k]; }); O.aliasSeen = OPT_DEF.aliasSeen = short.map(k => k.toUpperCase()).join(' '); }

/* ---------- boot ---------- */
function start(hot) {
  let loaded = null; if (hot && hot.doc) loaded = hot.doc; else { try { const s = localStorage.getItem('amario-cad-doc'); if (s) loaded = JSON.parse(s); } catch (e) {} }
  doc = loaded && Array.isArray(loaded.objects) && Array.isArray(loaded.layers) ? adopt(loaded) : newDoc();
  st.snapStep = +st.opt.snapStep || 0.25; st.grid = st.opt.showGrid !== false; cmdEl.style.fontSize = Math.max(10, Math.min(28, +st.opt.cmdFont || 14)) + 'px';
  buildGrids(); const phone = isPhone(); views.forEach(v => v.el.classList.toggle('act', v === av)); let vmode = '1'; try { vmode = localStorage.getItem('amario-cad-viewmode') || '1'; } catch (e) {} applyLook(); if (phone || vmode !== '4') maximize(views[1], true);
  resize();
  if (!loaded) ensureKernel().catch(() => null).then(() => { if (doc.objects.length) return; makeCabinet(lastCab, new THREE.Matrix4()); ensureLayer('Dimensions'); addObj(Object.assign(makeDim(V(0, 0, 0), V(30, 0, 0), V(15, 0, -5), CP[1]), { layer: 'Dimensions', a: [0, -24, 0], b: [30, -24, 0], off: [15, -24, -5] }));
    log('Example drawing: one 30" base cabinet with blind dado joinery. Type New for an empty drawing.'); dirty = true; commit(); hist = [JSON.stringify(doc)]; hi = 0; savedDoc = hist[0]; zoomExtents(); }); else { rebuildAll(); ensureKernel().catch(() => null); }
  dirty = true; commit(); hist = [JSON.stringify(doc)]; hi = 0;
  uiReady = true; let lay = null; try { lay = JSON.parse(localStorage.getItem('amario-cad-layout') || 'null'); } catch (e) {} applyDock(lay); histAny = doc.objects.some(o => o.hist); refreshPyTab(); syncStatus(); showPrompt(); refreshPanels(); syncViewTabs(); sideTitle();
  requestAnimationFrame(() => { views.forEach(v => { const r = v.el.getBoundingClientRect(); if (r.width > 2) { v.w = r.width; v.h = r.height; } }); zoomExtents(); });
  log('Type a command or tap a tool. Sizes are inches: 34 1/2, 3/4, 18mm, @30,24 and 12<45 all work.');
  try { if (window.claude && window.claude.hot) window.claude.hot.snapshot(() => ({ doc: JSON.parse(serialize(8e6)) })); } catch (e) {}
}
/* ---------- new version notice (website only): compares the version this page runs with the one published now ---------- */
const APPV = ((document.querySelector('script[src*="app.js?v="]') || {}).src || '').split('?v=')[1] || ''; let updSkip = '', updBusy = 0;
async function checkUpdate() { if (!APPV || !webSave || document.hidden || Date.now() - updBusy < 60000) return; updBusy = Date.now(); try { const r = await fetch(location.pathname, { cache: 'no-store' }); if (!r.ok) return; const v = ((await r.text()).match(/app\.js\?v=([a-z0-9]+)/) || [])[1]; if (v && v !== APPV && v !== updSkip) { $('#updbar').dataset.v = v; $('#updbar').hidden = false; } } catch (e) {} }
// what a refresh would lose: scans and meshes too large for the browser to keep, and script tabs that were not saved
function refreshLoss() { let n = 0, kept = true; doc.objects.concat(Object.values(doc.blocks || {}).flatMap(b => b.objs)).forEach(o => [o.data, o.cdata].forEach(k => { if (k && MESH.has(k)) n += MESH.get(k).byteLength; })); try { const d = serialize(2.5e6); localStorage.setItem('amario-cad-doc', d); kept = localStorage.getItem('amario-cad-doc') === d; } catch (e) { kept = false; } return { drawing: doc.objects.length > 0 && (n > 2.5e6 || !kept), scripts: sedTabs.filter(t => t.dirty).map(t => t.name) }; }
async function refreshNow() { try { await fetch(location.pathname, { cache: 'reload' }); } catch (e) {} location.reload(); }
{ const bar = document.createElement('div'); bar.id = 'updbar'; bar.hidden = true; bar.setAttribute('role', 'status'); bar.innerHTML = '<span>New version available</span><button type="button" class="btn pri" id="updgo">Refresh</button><button type="button" class="btn" id="updno">Later</button>'; document.body.appendChild(bar);
  const dlg = document.createElement('dialog'); dlg.id = 'upddlg'; dlg.innerHTML = '<h2>Save before refreshing</h2><p id="updwhy"></p><div class="btns"><button type="button" class="btn pri" id="updsave">Save drawing, then refresh</button><button type="button" class="btn" id="updany">Refresh without saving</button><button type="button" class="btn" id="updcancel">Cancel</button></div>'; document.body.appendChild(dlg);
  $('#updno').onclick = () => { updSkip = bar.dataset.v; bar.hidden = true; }; $('#updcancel').onclick = () => dlg.close(); $('#updany').onclick = refreshNow; $('#updsave').onclick = async () => { dlg.close(); if (await saveAs('json') === true) { if (!refreshLoss().scripts.length) setTimeout(refreshNow, 800); } };
  $('#updgo').onclick = () => { const L = refreshLoss(), w = []; if (L.drawing) w.push('This drawing holds a scan or mesh that is too large for the browser to keep. Save it to a file first, then open that file after the refresh.'); if (L.scripts.length) w.push(`These scripts are not saved: ${L.scripts.join(', ')}. Save them in the script editor first.`); if (!w.length) return refreshNow(); $('#updwhy').textContent = w.join(' '); $('#updsave').hidden = !L.drawing; dlg.showModal(); };
  if (APPV && webSave) { setInterval(checkUpdate, 300000); addEventListener('focus', checkUpdate); document.addEventListener('visibilitychange', checkUpdate); setTimeout(checkUpdate, 4000); } }

window.CAD = { run, submit, get doc() { return doc; }, sel, views, zoomExtents, runPy, st, bboxOf, toScreen, make3dm, toSTEP, sheetModel, sheetPDF, ensureRhino, dimGeom, edgeAt, featureEdges, segD, volOf: o => Math.abs(triVol(solidTris(o))) };
if (window.claude && window.claude.hot && window.claude.hot.ready) window.claude.hot.ready(d => start(d || {})); else start({});
})();
