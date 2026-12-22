"""Do measured constants fit arc/chord better than random numbers of the same size do?

Test 1: one circle, one line, whole numbers. arc/chord depends on t^2 = a/b only. How small can b be to hit the constant to
        1 part in 10 million (or to the measured uncertainty, if that is larger)?
Test 2: two circles with b <= 40: product or quotient of their arc/chord values. How close is the best hit?
Each constant competes with 200 random numbers within 2% of it. 'better than' near 100% would be a sign of something. The two planted numbers check that the test
notices a real fit."""
import numpy as np
from math import pi
from multiprocessing import Pool
from scipy.constants import physical_constants as P
def allowed(m):                      # squarefree part has only the prime 2 and primes 4k+1 (rule for whole-number drawings)
    p = 2
    while p*p <= m:
        c = 0
        while m % p == 0: m //= p; c += 1
        if c % 2 and p % 4 == 3: return False
        p += 1
    return m % 4 != 3
def val(a, b, far):
    t = np.sqrt(a/b); w = np.sqrt((b-a)/b); phi = np.arctan2(w, t); return ((pi-phi) if far else phi)/w
def smallest(T, tol, B=6_000_000):
    lo, hi = 0.0, 1.0-1e-15; far = T > pi/2     # t^2 that gives T exactly, by halving
    for _ in range(200):
        m = (lo+hi)/2; v = val(m, 1.0, far)
        if (v < T) == far: lo = m
        else: hi = m
    s = (lo+hi)/2; q = 1-s
    for start in range(2, B, 500_000):
        b = np.arange(start, min(B, start+500_000)); k = np.rint(b*q); ok = (k >= 1) & (k < b); b, k = b[ok], k[ok]
        hit = np.abs(val(b-k, b, far)/T-1) < tol
        for bb, kk in zip(b[hit], k[hit]):
            if allowed(int(bb-kk)*int(bb)): return int(bb), int(bb-kk)
    return B, 0
S = np.unique(np.round([val(a, b, f) for b in range(2, 41) for a in range(1, b) for f in (0, 1) if allowed(a*b)]+[pi/2], 12))
TWO = np.sort(np.concatenate([np.outer(S, S).ravel(), np.outer(S, 1/S).ravel()]))
def near(T):
    i = np.clip(np.searchsorted(TWO, T), 1, len(TWO)-1); return min(abs(TWO[i]/T-1), abs(TWO[i-1]/T-1))
def job(a): return smallest(*a)[0]
if __name__ == "__main__":
    g = lambda n: (P[n][0], P[n][2]/P[n][0])
    al, u = g("inverse fine-structure constant"); w, uw = g("weak mixing angle")
    L = [("1/fine-structure", al, u), ("proton/electron mass", *g("proton-electron mass ratio")), ("muon/electron mass", *g("muon-electron mass ratio")), ("tau/electron mass", *g("tau-electron mass ratio")),
         ("neutron/proton mass", *g("neutron-proton mass ratio")), ("1/weak mixing angle", 1/w, uw), ("proton magnetic (g)", *g("proton g factor")), ("Feigenbaum delta", 4.669201609102990, 1e-15),
         ("PLANTED: circle 13/50", float(val(13, 50, True)), 1e-15), ("PLANTED: two circles", float(val(9, 25, True)*val(5, 13, True)), 1e-15)]
    rng = np.random.default_rng(1); print(f"{'constant':22}{'value':>16}{'smallest b':>12}{'t^2':>20}{'better than':>13}{'  best two-circle error':>24}{'better than':>13}")
    with Pool(6) as p:
        for n, T, un in L:
            tol = max(un, 1e-7); D = T*(1+rng.uniform(-.02, .02, 200)); D = D[D > 1.0002][:200]
            b, a = smallest(T, tol); d = np.array(p.map(job, [(x, tol) for x in D], chunksize=5)); q1 = 100*((d > b).mean()+.5*(d == b).mean())
            e = near(T); e2 = np.array([near(x) for x in D]); q2 = 100*(e2 > e).mean(); far = e > .01   # too large for two small circles: says nothing
            print(f"{n:22}{T:16.9g}{b:12d}{(str(a)+'/'+str(b)) if a else 'none found':>20}{q1:12.0f}%{'out of range' if far else format(e, '.1e'):>24}{'-' if far else format(q2, '.0f')+'%':>13}", flush=True)
