"""Soundness test of the windowed refinement: real packings must never be discarded.
usage: selftest_windows.py B Nf configs.json        (configs: {"b":..., "configs":[{"p":[[x,y],...]},...]})"""
import sys, json, math
from fractions import Fraction as Fr
import numpy as np
import recheck_win as rc, refine22 as rf
B, Nf, cfg = sys.argv[1], int(sys.argv[2]), sys.argv[3]
Bq = Fr(B); Q = Bq - 4 / Bq; Bf, Qf = float(Bq), float(Q); data = json.load(open(cfg)); assert data["b"] <= Bf
P2 = math.ceil(2 * Nf / Q); PF = math.floor(2 * Nf / Q)
RG = np.array([0] + [math.ceil(Fr(v) * Nf / Q) for v in rc.LOWR[1:]], np.int64)
MOM = np.array([math.ceil(Fr(j * (j - 1), 2) * Nf * Nf / (Q * Q)) for j in range(23)], np.int64)
stat = {}; rng = np.random.default_rng(3); tested = 0
for cfgi in data["configs"]:
    Pp = np.array(cfgi["p"]); n = len(Pp); r = np.hypot(Pp[:, 0], Pp[:, 1]); th = np.arctan2(Pp[:, 1], Pp[:, 0])
    outer = r >= Qf; order = [int(i) for i in np.argsort(th)]; inner = [i for i in order if not outer[i]]; k = len(inner)
    if k < 2 or r[inner].min() < 0.05: continue
    pos_ = {i: a for a, i in enumerate(order)}
    c = np.array([(pos_[inner[(a + 1) % k]] - pos_[inner[a]]) % n - 1 for a in range(k)], np.int64)
    g = r[inner] * Nf / Qf; j = np.floor(g).astype(np.int64)
    lo = j - rng.integers(0, 40, k); hi = j + 1 + rng.integers(0, 40, k)        # a random window around each true radius
    pts, pos, H, D, alpha = rf.window_tables(B, Nf, lo, hi)
    lo0 = np.array([pos[int(a)] for a in lo], np.int64); hi0 = np.array([pos[int(b)] for b in hi], np.int64)
    tg = np.array([pos[int(a)] + (x - a) for a, x in zip(j, g)])                # true radius in grid coordinates
    leaves = np.zeros((1, 2, k), np.int64)
    st = rc.search(c, H, D, alpha, rc.TAU_UP, P2, PF, RG, MOM, 10 ** 9, leaves, tg, True, lo0, hi0, np.array(pts, np.int64), False)[0]
    stat[int(st)] = stat.get(int(st), 0) + 1; tested += 1
print(f"windowed selftest B={B} grid {Nf}: {tested} real packings; outcomes {stat}  (1 = survived, 9 = wrongly discarded)")
