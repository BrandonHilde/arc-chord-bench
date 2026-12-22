"""Tries to break HIGHDIM.md: builds the actual path of the proof on the actual surface |x+|^2 + e|x-|^2 = 1 and measures it.
Checks for many pairs, then hill-climbs for the worst: (1) the path never enters the solid, (2) length <= sqrt(1.93) chord + 2 sqrt(e) chord."""
import numpy as np, sys
n = 1500; t = np.linspace(0, 1, n+1); u = 1-t; ph = np.where(t < .5, 2*t*t, 1-2*u*u); q = np.where(t < .5, 1-2*t*t, 2*u*u); C, S = np.sin(np.pi*q/2), np.sin(np.pi*ph/2); C[-1] = 0; S[0] = 0; psi = 1-q*q
r = np.clip((t-.3)/.7, 0, 1)**2; rb = r[::-1]
P = lambda x: np.maximum(x, 0); G = lambda x, e: (P(x)**2).sum(-1)+e*(P(-x)**2).sum(-1); on = lambda x, e: x/np.sqrt(G(x, e))
def path(p, q_, e):
    """p, q_ on the surface, last coordinate 0 (the unused direction). Returns length / chord and the smallest G on the path."""
    if np.linalg.norm(P(p)) < np.linalg.norm(P(q_)): p, q_ = q_, p
    a, b = np.linalg.norm(P(p)), np.linalg.norm(P(q_)); rho = b/a; c = P(p)@P(q_)/a/b; L = np.sqrt(q*q*(1-rho**2)+rho**2); N = np.sqrt(C*C+rho**2*S*S+2*rho*c*S*C); f, g = L*C/N, L*S/N; f, g, R, Rb, Ps = (v[:, None] for v in (f, g, r, rb, psi))
    y = P(p)*f+P(q_)*g-np.where(p > 0, P(-q_)*R, 0)-np.where(q_ > 0, P(-p)*Rb, 0)-np.where((p <= 0) & (q_ <= 0), P(-p)*(1-Ps)+P(-q_)*Ps, 0)
    A = (p > 0) & (q_ < 0); B = (p < 0) & (q_ > 0); Q = f[:, 0]*r*(p[A]*-q_[A]).sum()+g[:, 0]*rb*(q_[B]*-p[B]).sum(); l = np.linalg.norm(p-q_); y[:, -1] = np.sqrt(e*l*l+2*Q)
    y = np.vstack([np.r_[p[:-1], 0], y, np.r_[q_[:-1], 0]]); return np.linalg.norm(np.diff(y, axis=0), axis=1).sum()/l, G(y, e).min()
def attack(e, m, seed, pairs, steps):
    k = np.random.default_rng(seed); worst = 0; low = 9
    def rnd():
        x = k.normal(size=m)*k.choice([1e-3, .1, 1, 1/np.sqrt(e)], size=m); return on(np.r_[np.where(k.random(m) < .5, np.abs(x)*min(1, 1), x), 0], e)
    def ok(x): return P(x).max() > 1e-12
    for i in range(pairs):
        p = rnd(); q_ = rnd() if i % 2 else on(p+np.r_[k.normal(size=m)*10**k.uniform(-3, 1), 0], e)
        if not (ok(p) and ok(q_)): continue
        v, g = path(p, q_, e); low = min(low, g); s = .3
        for _ in range(steps):
            p2, q2 = on(p*(1+np.r_[k.normal(size=m), 0]*s)+np.r_[k.normal(size=m), 0]*s*np.linalg.norm(p-q_)*(k.random() < .5), e), on(q_*(1+np.r_[k.normal(size=m), 0]*s)+np.r_[k.normal(size=m), 0]*s*np.linalg.norm(p-q_)*(k.random() < .5), e)
            if not (ok(p2) and ok(q2)) or np.linalg.norm(p2-q2) < 1e-6: continue
            w, g = path(p2, q2, e); low = min(low, g)
            if w > v: p, q_, v = p2, q2, w
            else: s = max(s*.9, 1e-3)
        worst = max(worst, v)
    return worst, low
if __name__ == "__main__":
    for m in (2, 3, 6): 
        e = float(sys.argv[1]); w, g = attack(e, m, m, int(sys.argv[2]), int(sys.argv[3])); b = 1.93**.5+2*e**.5; print(f"e {e:g}, {m} active directions: longest path/chord {w:.4f}, allowed {b:.4f}, smallest G on any path {g:.9f} (must be 1 or more): {'holds' if w <= b and g > 1-1e-9 else 'BROKEN'}", flush=True)
