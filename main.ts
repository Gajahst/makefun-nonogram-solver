// Nonogram: exact line DP propagation, loopy BP beliefs (weighted line DP), probing and belief-guided DFS with restarts.
import { mkdirSync as M, readdirSync as rd, readFileSync as rf, writeFileSync as Wf } from 'node:fs';
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input', O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const FA = Float64Array, Q = 80, A = () => new FA(Q * Q), V = () => new FA(Q + 1), CLS = [.05, .1, .02, .15, .07, .03];
const F = A(), B = A(), Eb = V(), Db = V(), Ce = V(), Z = V(), PP = V(), wf = V(), we = V(), pf = V(), pe = V(), R = new Int8Array(Q);
let wk, WL, nd, LIM, CL, seed;
PP[0] = 1;
const rnd = () => (seed = Math.imul(seed, 1103515245) + 12345 >>> 0) / 4294967296;
function line(s, a, L) {
const k = a.length, W = L + 1; wk += L * (k + 1);
for (let i = 0; i < L; i++) Eb[i + 1] = Eb[i] + (s[i] == 2);
F.fill(0, 0, (k + 1) * W); B.fill(0, 0, (k + 2) * W); F[0] = 1;
for (let j = 0; j <= k; j++) for (let i = 1; i <= L; i++) {
let v = s[i - 1] != 1 ? F[j * W + i - 1] : 0, p = i - a[j - 1];
if (j && p >= 0 && Eb[i] == Eb[p]) v += p ? s[p - 1] != 1 ? F[(j - 1) * W + p - 1] : 0 : +(j == 1);
F[j * W + i] = v;
}
if (!F[k * W + L]) return 0;
B[k * W + L] = 1;
for (let j = k; j >= 0; j--) for (let i = L - 1; i >= 0; i--) {
let v = s[i] != 1 ? B[j * W + i + 1] : 0, q = i + a[j];
if (j < k && q <= L && Eb[q] == Eb[i]) v += q == L ? +(j == k - 1) : s[q] != 1 ? B[(j + 1) * W + q + 1] : 0;
B[j * W + i] = v;
}
Db.fill(0);
for (let x = 0; x < L; x++) { let e = 0; if (s[x] != 1) for (let j = 0; j <= k; j++) e += F[j * W + x] * B[j * W + x + 1]; Ce[x] = e; }
for (let j = 0; j < k; j++) for (let p = 0, q = a[j]; q <= L; p++, q++) {
if (Eb[q] != Eb[p]) continue;
const l = p ? s[p - 1] != 1 ? F[j * W + p - 1] : 0 : +!j, r = q == L ? +(j == k - 1) : s[q] != 1 ? B[(j + 1) * W + q + 1] : 0;
if (l && r) for (let x = p; x < q; x++) Db[x] += l * r;
}
for (let x = 0; x < L; x++) { const f = s[x] != 2 && Db[x] > 0;
if (!s[x] && !Ce[x] && !f) return 0;
R[x] = s[x] ? 0 : Ce[x] ? f ? 0 : 2 : 1; }
return 1;
}
function dp(a, L) {
const k = a.length, W = L + 1; wk += L * (k + 1);
for (let x = 0; x < L; x++) { const v = wf[x]; Z[x + 1] = Z[x] + !v; PP[x + 1] = v ? PP[x] * v : PP[x]; }
const pr = (p, q) => Z[q] == Z[p] ? PP[q] / PP[p] : 0;
F.fill(0, 0, (k + 1) * W); B.fill(0, 0, (k + 1) * W); F[0] = B[k * W + L] = 1;
for (let j = 0; j <= k; j++) for (let i = 1; i <= L; i++) {
let v = F[j * W + i - 1] * we[i - 1], p = i - a[j - 1], m;
if (j && p >= 0 && (m = p ? we[p - 1] * F[(j - 1) * W + p - 1] : +(j == 1))) v += m * pr(p, i);
F[j * W + i] = v;
}
for (let j = k; j >= 0; j--) for (let i = L - 1; i >= 0; i--) {
let v = B[j * W + i + 1] * we[i], q = i + a[j], m;
if (j < k && q <= L && (m = q < L ? we[q] * B[(j + 1) * W + q + 1] : +(j == k - 1))) v += m * pr(i, q);
B[j * W + i] = v;
}
Db.fill(0);
for (let x = 0; x < L; x++) { let e = 0; for (let j = 0; j <= k; j++) e += F[j * W + x] * B[j * W + x + 1]; pe[x] = e * we[x]; }
for (let j = 0; j < k; j++) for (let p = 0, q = a[j]; q <= L; p++, q++) {
let m = p ? we[p - 1] * F[j * W + p - 1] : +!j;
if (m && (m *= q < L ? we[q] * B[(j + 1) * W + q + 1] : +(j == k - 1)) && (m *= pr(p, q))) { Db[p] += m; Db[q] -= m; }
}
for (let x = 0, c = 0; x < L; x++) pf[x] = (c += Db[x]) > 0 ? c : 0;
}
function S1(w, h, rows, cols, a) {
const N = w * h, mr = new FA(N).map(() => a > 5 ? .5 + .1 * (rnd() - .5) : .5), mc = new FA(N).fill(.5), bel = new FA(N).fill(.5);
const cl = v => v < CL ? CL : v > 1 - CL ? 1 - CL : v, S = new Int8Array(Q), dr = new Uint8Array(h).fill(1), dc = new Uint8Array(w).fill(1), cf = i => Math.abs(bel[i] - .5);
const out = () => nd > LIM || wk > WL, clr = () => { dr.fill(0); dc.fill(0); }, mk = i => dr[i / w | 0] = dc[i % w] = 1;
const set = (g, i, v) => { const t = g.slice(); t[i] = v; mk(i); return t; };
function prop(g) {
for (let any = 1; any;) { any = 0;
for (let d = 0; d < 2; d++) { const n = d ? w : h, L = d ? h : w, f = d ? dc : dr, o = d ? dr : dc;
for (let l = 0; l < n; l++) if (f[l]) { f[l] = 0;
for (let t = 0; t < L; t++) S[t] = g[d ? t * w + l : l * w + t];
if (!line(S, (d ? cols : rows)[l], L)) return 0;
for (let t = 0; t < L; t++) if (R[t]) { g[d ? t * w + l : l * w + t] = R[t]; o[t] = any = 1; } } }
}
return 1;
}
function sweep(g) {
for (let d = 0; d < 2; d++) { const n = d ? w : h, L = d ? h : w, mi = d ? mc : mr, mo = d ? mr : mc;
for (let l = 0; l < n; l++) {
for (let t = 0; t < L; t++) { const i = d ? t * w + l : l * w + t, v = g[i]; wf[t] = v ? +(v == 1) : 2 * mi[i]; we[t] = v ? +(v == 2) : 2 - 2 * mi[i]; }
dp((d ? cols : rows)[l], L);
for (let t = 0; t < L; t++) { const i = d ? t * w + l : l * w + t, s = pf[t] + pe[t]; if (g[i] || !s) continue;
const p = bel[i] = pf[t] / s, ef = p / mi[i], ee = (1 - p) / (1 - mi[i]); mo[i] = cl(ef / (ef + ee)); } } }
}
function dfs(g, s) {
if (++nd > LIM || wk > WL || !prop(g)) return;
while (s--) sweep(g);
const ord = []; for (let i = 0; i < N; i++) if (!g[i]) ord.push(i);
ord.sort((p, q) => cf(q) - cf(p) || p - q);
let forced = 0;
for (const i of ord.slice(0, 30)) { if (g[i]) continue; const v = bel[i] > .5 ? 1 : 2;
clr(); if (!prop(set(g, i, 3 - v))) { clr(); g[i] = v; mk(i); if (!prop(g)) return; forced = 1; } }
clr(); if (forced) sweep(g), sweep(g);
let best = -1, bs = -1;
for (let i = 0; i < N; i++) if (!g[i] && cf(i) > bs) bs = cf(best = i);
if (best < 0) return g;
const t = g.slice(); let nb = 0, r;
for (let i = 0; i < N; i++) if (!t[i] && cf(i) >= .999 - .5) { t[i] = bel[i] > .5 ? 1 : 2; mk(i); nb++; }
if (nb > 1 && ((r = dfs(t, 2)) || out())) return r;
const v = bel[best] > .5 ? 1 : 2;
for (const x of [v, 3 - v]) if ((r = dfs(set(g, best, x), 2)) || out()) return r;
}
return dfs(new Int8Array(N), 20);
}
const ids = rd(I).sort(), PZ = ids.map(id => rf(`${I}/${id}/puzzle.txt`, 'utf8').trim().split('\n'));
let AR = 0, tw = 0;
ids.forEach((id, n) => { const [w, h] = PZ[n][0].split(' ').map(Number); AR += w * h; M(`${O}/${id}`, { recursive: true }); Wf(`${O}/${id}/solution.txt`, ('.'.repeat(w) + '\n').repeat(h)); });
ids.forEach((id, n) => {
const [w, h] = PZ[n][0].split(' ').map(Number), c = PZ[n].slice(1).map(l => l.split(' ').map(Number).filter(x => x));
wk = nd = 0; WL = (7.5e8 - tw) * w * h / AR; AR -= w * h;
let g;
for (let a = 0; a < 60 && wk < WL && !g; a++) { seed = a + 1; CL = CLS[a % 6]; LIM = nd + 150; g = S1(w, h, c.slice(0, h), c.slice(h), a); }
tw += wk;
if (g) { let o = ''; for (let i = 0; i < w * h; i++) o += (g[i] == 1 ? '#' : '.') + (i % w == w - 1 ? '\n' : ''); Wf(`${O}/${id}/solution.txt`, o); }
});
