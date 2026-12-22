"""Tries to break HIGHDIM.md: builds the actual path of the proof on the actual surface |x+|^2 + e|x-|^2 = 1 and measures it.
Checks for many pairs, then hill-climbs, half the time for the largest energy and half for the least room: (1) the path never enters the solid,
(2) energy of the middle part <= 1.95 chord^2, (3) length <= sqrt(1.95) chord + 2 sqrt(e) chord. A sanity test, not a proof."""
import numpy as np, sys
n = 1500; t = np.linspace(0, 1, n+1); u = 1-t; ph = np.where(t < .5, 2*t*t, 1-2*u*u); psi = 1-(1-ph)**2; k1 = (11/6*u-u**3/2)*np.clip((t-.3)/.7, 0, 1); k2 = k1[::-1]
r = np.clip((t-.3)/.7, 0, 1)**2; rb = r[::-1]
P = lambda x: np.maximum(x, 0); G = lambda x, e: (P(x)**2).sum(-1)+e*(P(-x)**2).sum(-1); on = lambda x, e: x/np.sqrt(G(x, e))
def path(p, q_, e):
    """p, q_ on the surface, last coordinate 0 (the unused direction). Returns length / chord, energy / chord^2, and the least (G - 1) / (e chord^2) on the middle part."""
    if np.linalg.norm(P(p)) < np.linalg.norm(P(q_)): p, q_ = q_, p
    z = np.linalg.norm(P(p))*np.linalg.norm(P(q_)); d = 1-min(1, P(p)@P(q_)/z) if z > 0 else 1.; F = lambda x: (1-x)*(1+d*x*(.5+.5*d-d*x/3)); f, g, R, Rb, Ps = (v[:, None] for v in (F(ph), F(1-ph), r, rb, psi))
    y = P(p)*f+P(q_)*g-np.where(p > 0, P(-q_)*R, 0)-np.where(q_ > 0, P(-p)*Rb, 0)-np.where((p <= 0) & (q_ <= 0), P(-p)*(1-Ps)+P(-q_)*Ps, 0)
    A = (p > 0) & (q_ < 0); B = (p < 0) & (q_ > 0); Q = k1**2*(p[A]*-q_[A]).sum()+k2**2*(q_[B]*-p[B]).sum(); l = np.linalg.norm(p-q_); y[:, -1] = np.sqrt(e*l*l+2*Q)
    s = np.linalg.norm(np.diff(y, axis=0), axis=1); return (s.sum()+2*e**.5*l)/l, n*(s**2).sum()/l**2, (G(y, e).min()-1)/(e*l*l)
def attack(e, m, seed, pairs, steps):
    k = np.random.default_rng(seed); worst = work = 0; low = 9
    def rnd():
        x = k.normal(size=m)*k.choice([1e-3, .1, 1, 1/np.sqrt(e)], size=m)
        if k.random() < .25: return on(np.r_[-np.abs(x), 0], e)          # no positive coordinate at all
        return on(np.r_[np.where(k.random(m) < .5, np.abs(x), x), 0], e)
    zero = 0
    for i in range(pairs):
        p = rnd(); q_ = rnd() if i % 2 else on(p+np.r_[k.normal(size=m)*10**k.uniform(-3, 1), 0], e)
        if np.linalg.norm(p-q_) < 1e-3: continue
        zero += P(p).max() == 0 or P(q_).max() == 0
        score = (lambda a: a[1]) if i % 4 < 2 else (lambda a: -a[2]); a = path(p, q_, e); v = score(a); s = .3; worst, work, low = max(worst, a[0]), max(work, a[1]), min(low, a[2])
        for _ in range(steps):
            p2, q2 = on(p*(1+np.r_[k.normal(size=m), 0]*s)+np.r_[k.normal(size=m), 0]*s*np.linalg.norm(p-q_)*(k.random() < .5), e), on(q_*(1+np.r_[k.normal(size=m), 0]*s)+np.r_[k.normal(size=m), 0]*s*np.linalg.norm(p-q_)*(k.random() < .5), e)
            if np.linalg.norm(p2-q2) < 1e-3: continue
            a = path(p2, q2, e); w = score(a); worst, work, low = max(worst, a[0]), max(work, a[1]), min(low, a[2])
            if w > v: p, q_, v = p2, q2, w
            else: s = max(s*.9, 1e-3)
    return worst, work, low, zero
if __name__ == "__main__":
    e, bad = float(sys.argv[1]), 0
    for m in (2, 3, 6):
        w, a, g, z = attack(e, m, m, int(sys.argv[2]), int(sys.argv[3])); b = 1.95**.5+2*e**.5; fine = w <= b and a <= 1.95 and g > -1e-3; bad += not fine
        print(f"e {e:g}, {m} active directions ({z} pairs with a point without positive coordinates): longest path/chord {w:.4f} (allowed {b:.4f}), energy {a:.4f} (allowed 1.95), least room {g:.3f} (must be 0 or more): {'holds' if fine else 'BROKEN'}", flush=True)
    sys.exit(bad > 0)
