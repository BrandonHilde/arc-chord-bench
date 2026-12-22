"""How good is the lower limit 1.2625 of LOWER.md in high dimension? The shape of HIGHDIM.md for e -> 0 and N -> infinity is {|x_+| = 1}: all points
at distance 1 from the set where every coordinate is <= 0. This script looks for its worst pair. It is a search, not a proof.
Usage: limit_shape.py SEED ACTIVE_COORDINATES SECONDS     (one more coordinate, unused by both points, is always available to the path)"""
import numpy as np, sys, time
from scipy.optimize import minimize, minimize_scalar
pos = lambda x: np.maximum(x, 0)
def pair(b):                    # p = (1, -b), q = (-b, 1): up a cylinder by angle th, along the unit sphere, down a cylinder. Shortest over th.
    th = np.linspace(0, np.pi/2, 20001); return (2*np.sqrt(b*b+th*th)+np.arccos(np.sin(th)**2)).min()/(2**.5*(1+b))
def dist(a, b, K):              # shortest path with K straight pieces whose corners are outside; "true" = its length after pushing the pieces out to the surface
    m = len(a); t = np.linspace(0, 1, K+1)[1:-1, None]; row = np.arange(K-1)
    G = lambda z: (pos(z.reshape(-1, m))**2).sum(1)-1
    def J(z): M = np.zeros((K-1, (K-1)*m)); M[row[:, None], row[:, None]*m+np.arange(m)] = 2*pos(z.reshape(-1, m)); return M
    def E(z): d = np.diff(np.vstack([a, z.reshape(-1, m), b]), axis=0); return K*(d*d).sum(), (K*2*(d[:-1]-d[1:])).ravel()
    best = 9e9
    for lift, push in ((1., 0.), (.4, .7)):
        x = a*(1-t)+b*t; s = np.sin(np.pi*t[:, 0]); x[:, -1] += lift*s; x[:, :-1] += push*s[:, None]*(np.maximum(a, b)[:-1] > 0)
        for i in range(K-1):
            while (pos(x[i])**2).sum() < 1: x[i] += .05
        o = minimize(E, x.ravel(), jac=True, method="SLSQP", constraints=[dict(type="ineq", fun=G, jac=J)], options=dict(maxiter=150, ftol=1e-10))
        y = np.vstack([a, o.x.reshape(-1, m), b]); w = np.linspace(0, 1, 9)[:-1, None]; f = np.vstack([(y[:-1, None]*(1-w)+y[1:, None]*w).reshape(-1, m), b])
        n = np.linalg.norm(pos(f), axis=1); f = np.where(f > 0, f*np.maximum(1, 1/np.maximum(n, 1e-9))[:, None], f)       # push outside: a real path, so a true upper value
        best = min(best, np.linalg.norm(np.diff(f, axis=0), axis=1).sum())
    return best
def on(v): v = v.copy(); v[-1] = 0; n = np.linalg.norm(pos(v)); return np.where(v > 0, v/n, v) if n > 1e-6 else None
if __name__ == "__main__":
    seed, m, T = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3]); g = np.random.default_rng(seed); t0 = time.time(); top = (0,); starts = 0
    r = minimize_scalar(lambda b: -pair(b), bounds=(.8, 1.5), method="bounded")
    if seed == 0: print(f"pair (1,-b), (-b,1): worst {-r.fun:.6f} at b = {r.x:.4f};  lower limit of LOWER.md {(1+np.pi/4)/2**.5:.6f}")
    while time.time()-t0 < T:
        hard = starts % 2; base = np.zeros((2, m+1)); base[0, :2], base[1, :2] = (1, -1.05), (-1.05, 1); z = g.choice([.2, 1, 2])
        p, q = (on(base[k]*hard+(z if not hard else .5)*g.normal(size=m+1)) for k in (0, 1)); starts += 1
        if p is None or q is None or np.linalg.norm(p-q) < .05: continue
        v = dist(p, q, 14)/np.linalg.norm(p-q); s = .3
        while s > .02 and time.time()-t0 < T:
            p2, q2 = on(p+s*g.normal(size=m+1)), on(q+s*g.normal(size=m+1))
            if p2 is None or q2 is None or np.linalg.norm(p2-q2) < .05: s *= .8; continue
            w = dist(p2, q2, 14)/np.linalg.norm(p2-q2)
            if w > v: p, q, v = p2, q2, w
            else: s *= .93
        if v > top[0]: top = (v, p, q)
    print(f"{m} active coordinates, {starts} starts: largest {dist(top[1], top[2], 40)/np.linalg.norm(top[1]-top[2]):.4f}  p {top[1][:-1].round(2)}  q {top[2][:-1].round(2)}", flush=True)
