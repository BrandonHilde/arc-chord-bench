"""Soundness test (mine): follow a REAL feasible configuration down their branch-and-bound tree.
Their pruning must never reject a box that contains it.  Uses their own compiled functions
(matrix, close, half_ok) from a copy of their modules built for the test radius.
usage: track.py <module_dir> <configs.json>
<module_dir> must hold two files from their archive (folder n21_phase): propagate_layers.py unchanged, and
other_layers.py with line 6 changed to the test radius, for example
    B=F('4.50'); Q=B-4/B; N=256; SCALE=10**8"""
import sys, json, math
import numpy as np
moddir, cfgfile = sys.argv[1], sys.argv[2]
sys.path.insert(0, moddir)
import other_layers as s
import propagate_layers as p
from numba import njit

TOL = 1e-9
@njit
def inside(tg, lo, hi):
    for i in range(len(tg)):
        if tg[i] < lo[i] - TOL or tg[i] > hi[i] + TOL: return False
    return True

@njit
def track(c, H, D, alpha, tau, pair_min, moment, mode, target):
    # mirrors propagate_layers.search line by line, but only descends into the child holding `target`
    k = len(c); m = np.sum(c); cap = len(H) - 1
    while cap > 0 and 2 * H[cap - 1] + (m - 1) * alpha > tau: cap -= 1
    tg = target.copy()
    lo = np.zeros(k, np.int64); hi = np.full(k, cap, np.int64)
    if not inside(tg, lo, hi): return 1, 0
    upper = np.empty((k, k), np.int64); hu = np.empty(k, np.int64); nodes = 0
    while True:
        nodes += 1
        for rep in range((5 if mode == 2 else 3) if mode else 1):
            for i in range(k):
                for j in range(k):
                    if i != j: lo[i] = max(lo[i], pair_min - 1 - hi[j])
            if np.any(lo > hi): return 2, nodes
            if not inside(tg, lo, hi): return 3, nodes
            for i in range(k):
                good = True
                for j in range(k):
                    if i != j and lo[j] < pair_min: good = False; break
                if good and hi[i] > 0: lo[i] = 0; hi[i] = 0; tg[i] = 0.0; break
            W, ok = s.matrix(c, lo, hi, H, D, alpha, tau, pair_min, moment)
            if not ok: return 4, nodes
            v = W[k - 1, 0]
            for i in range(k - 1): v += W[i, i + 1]
            if v > 0: return 5, nodes
            if not s.close(W): return 6, nodes
            if not mode: break
            for i in range(k): hu[i] = (tau - (m - 1) * alpha) // 2
            for i in range(k):
                C = 0
                for step in range(1, k):
                    j = (i + step) % k; C += c[(i + step - 1) % k]
                    up = -W[j, i] + (tau if j < i else 0)
                    upper[i, j] = min(up, tau - W[i, j] - (tau if j < i else 0))
                    if C > 0:
                        hbound = up - (C - 1) * alpha
                        hu[i] = min(hu[i], hbound - H[lo[j]])
                        hu[j] = min(hu[j], hbound - H[lo[i]])
            change = False
            for i in range(k):
                if hi[i] <= lo[i]: continue
                mid = (lo[i] + hi[i]) // 2
                if hi[i] - lo[i] <= 1: continue
                lowok = p.half_ok(i, lo[i], mid, lo, hi, H, D, upper, hu, pair_min)
                highok = p.half_ok(i, mid, hi[i], lo, hi, H, D, upper, hu, pair_min)
                if not lowok and not highok: return 7, nodes
                if not lowok:
                    if mode == 2:
                        a = mid; b = hi[i]
                        while b - a > 1:
                            x = (a + b) // 2
                            if p.half_ok(i, lo[i], x, lo, hi, H, D, upper, hu, pair_min): b = x
                            else: a = x
                        mid = a
                    lo[i] = mid; change = True
                elif not highok:
                    if mode == 2:
                        a = lo[i]; b = mid
                        while b - a > 1:
                            x = (a + b) // 2
                            if p.half_ok(i, x, hi[i], lo, hi, H, D, upper, hu, pair_min): a = x
                            else: b = x
                        mid = b
                    hi[i] = mid; change = True
                if not inside(tg, lo, hi): return 8, nodes
            if not change: break
        widths = hi - lo; i = np.argmax(widths)
        if widths[i] <= 1: return 0, nodes
        mid = (lo[i] + hi[i]) // 2
        if tg[i] <= mid: hi[i] = mid
        else: lo[i] = mid

H, D, alpha, pair_min, moment = s.tables()
B = float(s.B); Q = float(s.Q); N = s.N
data = json.load(open(cfgfile)); assert data["b"] <= B + 1e-15
codes = {}; profiles = {}; fails = []; minproj = 9.0
for ci, cfg in enumerate(data["configs"]):
    P = np.array(cfg["p"]); r = np.hypot(P[:, 0], P[:, 1]); th = np.arctan2(P[:, 1], P[:, 0])
    outer = r >= Q                       # projection lemma: these go to the boundary circle of radius B
    r2 = np.where(outer, B, r); X = np.column_stack([r2 * np.cos(th), r2 * np.sin(th)])
    dd = np.sqrt(((X[:, None] - X[None]) ** 2).sum(-1)) + 9 * np.eye(len(X)); minproj = min(minproj, dd.min())
    if dd.min() < 2 - 1e-12: fails.append((ci, "projection lemma violated", float(dd.min()))); continue
    order = np.argsort(th); inner = [i for i in order if not outer[i]]; k = len(inner); m = int(outer.sum())
    if k < 2: continue
    c = np.zeros(k, np.int64); pos = {i: n for n, i in enumerate(order)}
    for a in range(k):
        i0, i1 = pos[inner[a]], pos[inner[(a + 1) % k]]
        c[a] = (i1 - i0) % len(order) - 1 if k > 1 else m
    if k == 1: c[0] = m
    assert c.sum() == m, (c, m)
    tg = r[inner] * N / Q
    profiles[(m, k)] = profiles.get((m, k), 0) + 1
    for mode in (0, 1, 2):
        code, nodes = track(c, H, D, alpha, s.TAU_UP, pair_min, moment, mode, tg)
        codes[code] = codes.get(code, 0) + 1
        if code: fails.append((ci, "mode", mode, "code", int(code), "profile", (m, k), c.tolist()))
print("module radius B =", s.B, " grid N =", N, " configs:", len(data["configs"]))
print("profiles (outer, inner):", dict(sorted(profiles.items())))
print("smallest distance after projecting to the boundary:", round(float(minproj), 9))
print("outcomes (0 = real packing survived to a terminal box):", codes)
print("FALSE EXCLUSIONS:", len(fails)); [print("  ", f) for f in fails[:10]]
