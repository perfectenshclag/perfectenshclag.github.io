/* The dots at the top of the page. They take four shapes, and every one of them is moved and drawn right here,
   by the visitor's own processor: no 3D library and no GPU code. Runs in a worker, so the page never waits for it. */
'use strict';
const TAU = Math.PI * 2, GOLD = Math.PI * (3 - Math.sqrt(5)), { sin, cos, exp, abs, sqrt, min, max, floor } = Math;
const clamp = (v, a = 0, b = 1) => (v < a ? a : v > b ? b : v), mix = (a, b, k) => a + (b - a) * k, smooth = (v) => (v <= 0 ? 0 : v >= 1 ? 1 : v * v * (3 - 2 * v));
const size = (gap) => gap * .36 / (.0043 * sqrt(20000 / N));      // dots a little apart, whatever the spacing
let seed = 11; const rnd = () => (seed = (seed * 16807) % 2147483647) / 2147483647;

let canvas, ctx, W = 2, H = 2, A = 2, U = 1, N = 0, words = null, img, px;
let on = true, calm = false, timer = 0, shapes = [], shape = 0, turn = 0, born = 0;      // turn: how far the change to the new shape is, 0 to 1; born: when it began
let now_, was, w1, w2, w3, sx, sy, mx = 0, my = 0, tx = 0, ty = 0, hand = null, moved = -1e9, most = 1e9, eased = 0, ms = 0, told = 0;
const room = (n) => ({ x: new Float32Array(n), y: new Float32Array(n), z: new Float32Array(n), s: new Float32Array(n), b: new Float32Array(n), v: new Float32Array(n) });

// Every shape keeps its dots in order from left to right, so a change of shape flows instead of exploding.
function ordered(n, key, ...arrays) {
  const k = Float32Array.from({ length: n }, (_, i) => key(i) + (rnd() - .5) * .3), o = Uint32Array.from({ length: n }, (_, i) => i).sort((a, b) => k[a] - k[b]);
  return arrays.map((a) => a.constructor.from(o, (i) => a[i]));
}
const speech = (t) => { const p = t % 4.4, e = smooth(p / .25) * smooth((3 - p) / .4); return e * (.45 * abs(sin(t * 8.7)) + .35 * abs(sin(t * 5.1 + 1)) + .2 * abs(sin(t * 13.3))); };

/* 1. a voice */
function wave() {
  const L = 34, M = floor(N / L), X = new Float32Array(N), Q = new Float32Array(N), E = new Float32Array(N);
  for (let j = 0; j < N; j++) { const u = -1 + 2 * ((floor(j / L) + .5) / (M + 1)); X[j] = u; Q[j] = (j % L) / (L - 1); E[j] = cos(clamp(u, -1, 1) * Math.PI / 2) ** 1.5; }
  const B = max(A, 1.75), f1 = 2.35 * B, f2 = 4.2 * B, f3 = 8.4 * B;
  return (t, o) => {
    const say = calm ? .7 : .25 + .75 * speech(t * .8);
    for (let i = 0; i < N; i++) {
      const u = X[i], q = Q[i], e = E[i], c = 1 - abs(2 * q - 1);
      const y = e * (sin(u * f1 + t * 1.7 + q * 2.1) * (.6 + .24 * say) + sin(u * f2 - t * 2.6 + q * 3.5) * .32 * say + sin(u * f3 + t * 5.2 + q * 1.2) * .1 * say), h = y * y / 1.04;
      o.x[i] = u * A * 1.03; o.y[i] = y / sqrt(sqrt(1 + h * h)); o.z[i] = (q - .5) * .9 * e;          // tall, but never past the edge
      o.b[i] = (.22 + .78 * c * sqrt(c)) * (.45 + .55 * e); o.v[i] = smooth(q * 1.5 - .35); o.s[i] = .78 + .5 * c;
    }
  };
}

/* 2. hello, in sixteen languages */
function hello() {
  const K = 16, GAP = .95, LINE = 1.62, wide = Array.from(words.subarray(K, 2 * K), (w) => w / 1000), run = (i, j) => { let w = -GAP; for (; i < j; i++) w += wide[i] + GAP; return w; };
  // the words keep their order and are split into as many rows as make them biggest, each row about as long as the others
  let unit = 0, rows = [], long = 1;
  for (let n = 1, f = Array.from({ length: K + 1 }, (_, j) => (j ? run(0, j) : 0)), cuts = []; n < 10; n++) {
    if (n > 1) { const g = [], c = []; for (let j = 0; j <= K; j++) { g[j] = 1e9; for (let i = n - 1; i < j; i++) { const v = max(f[i], run(i, j)); if (v < g[j]) { g[j] = v; c[j] = i; } } } f = g; cuts.push(c); }
    const u = min(2 * A * .93 / f[K], 1.9 / ((n - 1) * LINE + 1.5)); if (u <= unit) continue;
    unit = u; long = f[K]; rows = []; for (let k = cuts.length - 1, j = K; j; k--) { const i = k >= 0 ? cuts[k][j] : 0; rows.unshift([i, j]); j = i; }
  }
  const line = rows.length > 1 ? min(LINE * 1.3, (1.9 / unit - 1.5) / (rows.length - 1)) : 0, X = new Float32Array(N), Y = new Float32Array(N), G = new Int8Array(N), at = [], take = []; let used = 0;
  rows.forEach(([i, j], r) => { const w = run(i, j) + GAP, gap = j - i > 1 ? min(GAP * 2.2, GAP + (long + GAP - w) / (j - i - 1)) : GAP; let x = -(w + (gap - GAP) * (j - i) - gap) / 2; for (; i < j; i++) { at.push([x, ((rows.length - 1) / 2 - r) * line - .52]); x += wide[i] + gap; } });
  for (let l = 0; l < K; l++) used += take[l] = floor(words[l] * N / 20000);
  for (let l = 0; used < N; l = (l + 1) % K) if (take[l] < words[l]) { take[l]++; used++; }
  for (let l = 0, from = 2 * K, j = 0; l < K; from += 2 * words[l++]) for (let k = 0; k < take[l]; k++, j++) { X[j] = (at[l][0] + words[from + 2 * k] / 8000) * unit; Y[j] = (at[l][1] + words[from + 2 * k + 1] / 24000 - .6) * unit; G[j] = l; }
  const [x, y, g] = ordered(N, (i) => X[i], X, Y, G), lit = new Float32Array(K), dot = min(1.1, size(unit * .0423 * sqrt(20000 / N)));
  return (t, o) => {
    for (let k = 0; k < K; k++) { const p = (((t - 1.2) * 2.3 - k) % K + K) % K; lit[k * 5 % K] = calm ? (k ? 0 : 1) : smooth(p / .4) * smooth((2.4 - p) / 1.2); }      // one after another, hopping across the rows
    for (let i = 0; i < N; i++) { const k = lit[g[i]]; o.x[i] = x[i]; o.y[i] = y[i]; o.z[i] = k * .14; o.b[i] = .82 + .18 * k; o.v[i] = k; o.s[i] = dot * (1 + .16 * k); }
  };
}

/* 3. a heart, and its trace */
function heart() {
  const P = [], F = (x, y, z) => x * x + 2.25 * z * z + y * y - 1 - y * Math.cbrt(x * x + .1125 * z * z);
  const trace = (x) => { const p = ((x + 9) * .95) % 1.25, g = (m, w) => exp(-(((p - m) / w) ** 2)); return .1 * g(.22, .05) - .13 * g(.375, .016) + .95 * g(.42, .02) - .24 * g(.465, .017) + .2 * g(.72, .07); };
  // the trace runs in from the left edge and out to the right one, evenly dotted along its length
  const line = []; let long = 0; for (const [a, b] of [[-A * 1.02, -.84], [.84, A * 1.02]]) for (let x = a, q = null; x < b; x += .002) { const p = [x, trace(x) * .62 - .02]; if (q) long += Math.hypot(p[0] - q[0], p[1] - q[1]); line.push([p[0], p[1], long]); q = p; }
  const nh = N - floor(min(.24, long * .034) * N);
  const fill = (tries) => { P.length = 0; for (let j = 0; j < tries; j++) {
    const z = 1 - 2 * (j + .5) / tries, r = sqrt(1 - z * z), f = j * GOLD, dx = cos(f) * r, dy = sin(f) * r; let lo = 0, hi = 1.7;
    for (let k = 0; k < 24; k++) { const m = (lo + hi) / 2; F(dx * m, dy * m, z * m) < 0 ? lo = m : hi = m; }
    const x = dx * lo, y = dy * lo, w = z * lo, h = 1e-3, gx = F(x + h, y, w) - F(x - h, y, w), gy = F(x, y + h, w) - F(x, y - h, w), gz = F(x, y, w + h) - F(x, y, w - h), g = sqrt(gx * gx + gy * gy + gz * gz) || 1;
    if (gz / g > -.2) P.push([x, y, w, gx / g, gy / g, gz / g]);
  } };
  fill(1500); fill(floor(1500 * nh / P.length));          // a rough count first, then just as many as it takes: no holes
  const nt = N - P.length;
  for (let j = 0, k = 0; j < nt; j++) { const at = (j + .5) / nt * long; while (k < line.length - 1 && line[k][2] < at) k++; const wob = () => (rnd() - .5) * .024; P.push([line[k][0] + wob(), line[k][1] + wob(), 0, 0, 0, 9]); }
  const col = (c) => Float32Array.from(P, (p) => p[c]), [X, Y, Z, NX, NY, NZ] = ordered(N, (i) => P[i][0], col(0), col(1), col(2), col(3), col(4), col(5));
  return (t, o) => {
    const p = (t * 1.12) % 1, beat = calm ? 0 : exp(-(((p - .1) / .055) ** 2)) + .55 * exp(-(((p - .31) / .07) ** 2)), S = .77 * (1 + .075 * beat), yaw = (calm ? .25 : sin(t * .55) * .42) + mx * .3, c = cos(yaw), s = sin(yaw), head = -A * 1.1 + ((t * .46) % 1.25) * A * 2.2;
    for (let i = 0; i < N; i++) {
      if (NZ[i] > 5) { const back = head - X[i], g = calm ? .8 : back >= 0 ? exp(-back * 1.5) : back > -.02 ? 1 : 0; o.x[i] = X[i]; o.y[i] = Y[i]; o.z[i] = 0; o.b[i] = .2 + .8 * g; o.v[i] = 0; o.s[i] = .82 + .4 * g; continue; }
      const x = X[i], z = Z[i], n = NX[i] * c + NZ[i] * s, m = NZ[i] * c - NX[i] * s, d = max(0, -.5 * n + .55 * NY[i] + .67 * m), h = max(0, -.27 * n + .3 * NY[i] + .915 * m), g = h ** 26;
      o.x[i] = (x * c + z * s) * S; o.y[i] = (Y[i] - .1) * S; o.z[i] = (z * c - x * s) * S; const f = clamp(m * 5 + .35); o.b[i] = (.2 + .72 * d + .5 * g + .12 * beat) * f; o.v[i] = 1 - .92 * g; o.s[i] = .82 + .34 * d + .3 * g;
    }
  };
}

/* 4. a forecast: what was, in white, and what will be, in violet, less sure toward the top */
function bars() {
  const nb = A < 1.5 ? 11 : 18, guess = A < 1.5 ? 4 : 6, wide = min(A * 1.86, 4.5), pitch = wide / nb, w = pitch * .66, tall = 1.84;
  const hs = Array.from({ length: nb }, (_, i) => { const u = i / (nb - 1); return tall * clamp(.2 + .56 * u ** 1.25 + .1 * sin(i * 1.18 + .6) + .035 * sin(i * 2.9), .12, .84); });
  let g = sqrt(hs.reduce((a, h, i) => a + w * h * (i >= nb - guess ? 1.2 : 1), 0) / N); const P = [];
  do { P.length = 0; g *= 1.006; for (let i = 0; i < nb; i++) {
    const fut = i >= nb - guess, cols = max(3, Math.round(w / g)), gx = w / cols, top = hs[i] * (fut ? 1.2 : 1), x0 = -wide / 2 + (i + .5) * pitch;
    for (let y = g / 2; y < top; y += g) for (let c = 0; c < cols; c++) P.push([x0 + (c + .5 - cols / 2) * gx, y - .94, y / hs[i], fut ? 1 : 0]);
  } } while (P.length > N * .975);
  for (let j = 0, m = N - P.length; j < m; j++) P.push([((j + .5) / m * 2 - 1) * wide * .52, -.968, -1, 0]);
  const col = (c) => Float32Array.from(P, (p) => p[c]), [X, Y, E, V] = ordered(N, (i) => P[i][0], col(0), col(1), col(2), col(3)), dot = size(g);
  return (t, o) => {
    const sweep = calm ? 9 : -wide * .62 + ((t * .3) % 1.3) * wide * 1.25;
    for (let i = 0; i < N; i++) {
      const e = E[i], d = X[i] - sweep, l = exp(-d * d * 14); let b = e < 0 ? .5 : .26 + .5 * e + (V[i] ? .14 : 0); if (V[i] && e > .7) b = .75 * (1.2 - e) / .5;
      o.x[i] = X[i]; o.y[i] = Y[i]; o.z[i] = 0; o.b[i] = b + l * .4 * (V[i] && e > .7 ? (1.2 - e) / .5 : 1); o.v[i] = V[i]; o.s[i] = dot * (1 + l * .3);
    }
  };
}

function stage(m) {
  const n = min(m.n, most), sameDots = n === N; W = m.w; H = m.h; A = W / H; U = H / 2 * .97; N = n; canvas.width = W; canvas.height = H; img = ctx.createImageData(W, H); px = new Uint32Array(img.data.buffer);
  seed = 11; shapes = [wave(), hello(), heart(), bars()];
  if (!sameDots) {
    now_ = room(N); was = room(N); sx = new Float32Array(N); sy = new Float32Array(N); [w1, w2, w3] = [0, 1, 2].map(() => Float32Array.from({ length: N }, () => rnd() * 2 - 1));
    for (let i = 0; i < N; i++) { was.x[i] = (i / N * 2 - 1) * A * 1.1; was.y[i] = (rnd() * 2 - 1) * 1.05; was.z[i] = (rnd() - .5) * 1.5; was.s[i] = .8; was.b[i] = 0; was.v[i] = rnd(); }
    turn = calm ? 1 : 0; seen = null;
  }
}

let seen = null;
function change(i) { if (i === shape) return; shape = i; born = calm ? 0 : start; moved = performance.now(); if (!seen) return; for (const k in was) was[k].set(seen[k]); turn = calm ? 1 : 0; }

const INK = [222, 232, 240], ACC = [226, 96, 214];
function draw(t, dt) {
  const o = now_; shapes[shape](t - born, o); turn = min(1, turn + dt / 1.7);
  mx += (tx - mx) * .12; my += (ty - my) * .12;
  if (turn < 1) for (let i = 0; i < N; i++) {
    const e = smooth((turn * 1.42 - .42 * i / N)), k = sin(e * Math.PI) * .2;
    o.x[i] = mix(was.x[i], o.x[i], e) + w1[i] * k; o.y[i] = mix(was.y[i], o.y[i], e) + w2[i] * k; o.z[i] = mix(was.z[i], o.z[i], e) + w3[i] * k * 2; o.s[i] = mix(was.s[i], o.s[i], e); o.b[i] = mix(was.b[i], o.b[i], e); o.v[i] = mix(was.v[i], o.v[i], e);
  }
  seen = o; px.fill(0);
  const r0 = .0043 * U * sqrt(20000 / N), lean = shape === 2 ? 0 : mx * .2, cy = cos(lean), si = sin(lean), hx = hand ? hand.x : -1e6, hy = hand ? hand.y : -1e6, reach = .3 * U, r2 = reach * reach, push = .15 * U, stiff = hand ? .22 : .1;
  for (let i = 0; i < N; i++) {
    const b = o.b[i]; if (b < .03) continue;
    const x = o.x[i] * cy + o.z[i] * si, z = o.z[i] * cy - o.x[i] * si, p = 4.4 / (4.4 - z); let X = W / 2 + x * p * U, Y = H / 2 - o.y[i] * p * U;
    const ax = X - hx, ay = Y - hy, q = ax * ax + ay * ay; let gx = 0, gy = 0; if (q < r2 && q > 1) { const d = sqrt(q), f = 1 - d / reach, g = f * f * push / d; gx = ax * g; gy = ay * g; }
    sx[i] += (gx - sx[i]) * stiff; sy[i] += (gy - sy[i]) * stiff; X += sx[i]; Y += sy[i];
    const r = r0 * o.s[i] * p, a = 255 * (b > 1 ? 1 : b), v = o.v[i], c = (mix(INK[2], ACC[2], v) << 16) | (mix(INK[1], ACC[1], v) << 8) | mix(INK[0], ACC[0], v);
    const x0 = max(0, floor(X - r)), x1 = min(W - 1, floor(X + r + 1)), y0 = max(0, floor(Y - r)), y1 = min(H - 1, floor(Y + r + 1));
    for (let yy = y0; yy <= y1; yy++) for (let xx = x0; xx <= x1; xx++) {
      const ex = xx + .5 - X, ey = yy + .5 - Y, k = r + .5 - sqrt(ex * ex + ey * ey); if (k <= 0) continue;
      const al = (k >= 1 ? a : a * k) | 0, at = yy * W + xx; if (al > px[at] >>> 24) px[at] = (al << 24) | c;
    }
  }
  ctx.putImageData(img, 0, 0);
}

let last = 0, start = 0; const again = self.requestAnimationFrame ? (f) => self.requestAnimationFrame(f) : (f) => setTimeout(() => f(performance.now()), 16);
function tick() {
  timer = 0; if (!on || !px) return; const n = performance.now(), busy = turn < 1 || n - moved < 1500, gap = busy ? 14 : 30;          // 60 pictures a second while something changes, 30 at rest
  if (n - last < gap) { timer = again(tick); return; }
  const dt = min(.05, (n - last) / 1000 || .016); last = n; start += dt; draw(start, dt);
  const m = performance.now() - n; ms = ms ? ms * .93 + m * .07 : m; if (ms > 22 && N > 5000 && start - eased > 3) { most = N >> 1; eased = start; ms = 0; stage({ w: W, h: H, n: N }); turn = 1; }      // a slow computer gets half the dots, still evenly spread
  if (calm || n - told > 1500) { told = n; self.postMessage({ t: 'stats', ms, n: N }); }
  if (!calm) timer = again(tick);
}
const go = () => { if (!timer && on && px) { last = last && performance.now() - last < 200 ? last : performance.now() - 16; timer = again(tick); } };

self.onmessage = ({ data: m }) => {
  if (m.t === 'open') { canvas = m.canvas; ctx = canvas.getContext('2d'); words = new Uint16Array(m.words); calm = m.calm; stage(m); if (calm) { start = 1.6; turn = 1; draw(start, 0); } go(); self.postMessage({ t: 'ready' }); }
  else if (!canvas) return;
  else if (m.t === 'stage') { stage(m); if (calm) draw(start, 0); go(); }
  else if (m.t === 'shape') { change(m.i); if (calm) draw(start, 0); go(); }
  else if (m.t === 'hand') { hand = m.x === null ? null : { x: m.x, y: m.y }; tx = hand ? m.nx : 0; ty = hand ? m.ny : 0; moved = performance.now(); }
  else if (m.t === 'run') { on = m.on; go(); }
};
