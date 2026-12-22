"""Tests steps 1 and 2 of LOWER.md on random solids {x : a_i.x <= b_i} in dimension N: the largest ball, two touching points at an angle of at least
acos(-1/N), and two opposite surface points at equal distance rho <= 1/sin(angle/2). Needs numpy and scipy."""
import numpy as np
from math import *
from scipy.optimize import linprog, brentq
r = np.random.default_rng(1); f = lambda al: cos(al)+al*sin(al)
for N in (2, 3, 4, 6):
    lo = 9; tight = 0
    for trial in range(1500):
        m = N+1+r.integers(0, 12); A = r.normal(size=(m, N))*r.choice([1, 1, 3], size=N); A = np.vstack([A, -A.mean(0)*3+r.normal(size=N)*.3]); A /= np.linalg.norm(A, axis=1)[:, None]; b = r.uniform(.5, 2, size=len(A))
        R = linprog(np.r_[np.zeros(N), -1], A_ub=np.c_[A, np.ones(len(A))], b_ub=b, bounds=[(-50, 50)]*N+[(0, None)], method="highs")
        if R.status or np.abs(R.x[:N]).max() > 49: continue
        c, rad = R.x[:N], R.x[N]; h = (b-A@c)/rad; T = A[h < 1+1e-7]; C = T@T.T; i, j = np.unravel_index(C.argmin(), C.shape); assert C.min() <= -1/N+1e-6, (N, C.min())
        th = acos(max(-1, C.min())); rf = lambda v: 1/max((A@v/h).max(), 1e-9); u, w = T[i], -T[j]; ph = acos(min(1, u@w))
        if ph < 1e-6: rho = 1.
        else: v = lambda s: (sin(ph-s)*u+sin(s)*w)/sin(ph); g = lambda s: rf(v(s))-rf(-v(s)); s = brentq(g, 0, ph) if g(0)*g(ph) < 0 else (0 if abs(g(0)) < 1e-9 else ph); rho = rf(v(s)); assert abs(rf(-v(s))-rho) < 1e-6*rho
        assert rho <= 1/sin(th/2)+1e-6; al = asin(1/rho); lo = min(lo, f(al)); tight += 1
    print(f"space dimension {N}: {tight} random bodies, smallest bound found {lo:.5f}, theorem says at least {f(acos(-1/N)/2):.5f}", flush=True)
