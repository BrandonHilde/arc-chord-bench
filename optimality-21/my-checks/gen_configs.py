"""Generate tight feasible configurations of 21 points (pairwise distance >= 2, inside radius b).
My own code; used to test whether the other party's pruning ever discards a real packing."""
import sys, json, numpy as np
from scipy.optimize import minimize
b = float(sys.argv[1]); count = int(sys.argv[2]); seed = int(sys.argv[3]); out = sys.argv[4]
n = 21; MARG = 1e-7
rng = np.random.default_rng(seed)
iu = np.triu_indices(n, 1)
def cons_pair(x):
    p = x.reshape(n, 2); d = p[iu[0]] - p[iu[1]]
    return (d * d).sum(1) - (2 + MARG) ** 2
def jac_pair(x):
    p = x.reshape(n, 2); d = p[iu[0]] - p[iu[1]]
    J = np.zeros((len(iu[0]), 2 * n)); r = np.arange(len(iu[0]))
    J[r, 2 * iu[0]] = 2 * d[:, 0]; J[r, 2 * iu[0] + 1] = 2 * d[:, 1]
    J[r, 2 * iu[1]] = -2 * d[:, 0]; J[r, 2 * iu[1] + 1] = -2 * d[:, 1]
    return J
def cons_wall(x):
    p = x.reshape(n, 2); return (b - MARG) ** 2 - (p * p).sum(1)
def jac_wall(x):
    J = np.zeros((n, 2 * n)); r = np.arange(n)
    J[r, 2 * r] = -2 * x[0::2]; J[r, 2 * r + 1] = -2 * x[1::2]
    return J
def energy(x):
    p = x.reshape(n, 2); d = p[iu[0]] - p[iu[1]]; dist = np.sqrt((d * d).sum(1))
    e = np.maximum(0, 2.05 - dist); rad = np.sqrt((p * p).sum(1)); w = np.maximum(0, rad - (b - 0.02))
    return (e * e).sum() + (w * w).sum()
found = []; tries = 0
while len(found) < count and tries < 40 * count:
    tries += 1
    r = b * np.sqrt(rng.uniform(0, 1, n)); t = rng.uniform(0, 2 * np.pi, n)
    x0 = np.column_stack([r * np.cos(t), r * np.sin(t)]).ravel()
    x0 = minimize(energy, x0, method="L-BFGS-B", options=dict(maxiter=400)).x
    w = rng.uniform(-1, 1, n)
    if rng.uniform() < 0.5: w = np.where(rng.uniform(size=n) < rng.uniform(0.3, 0.7), -1.0, 1.0) * rng.uniform(0.2, 1, n)
    obj = lambda x: float((w * (x.reshape(n, 2) ** 2).sum(1)).sum())
    gobj = lambda x: (2 * np.repeat(w, 2) * x)
    res = minimize(obj, x0, jac=gobj, method="SLSQP", options=dict(maxiter=300, ftol=1e-12),
                   constraints=[dict(type="ineq", fun=cons_pair, jac=jac_pair), dict(type="ineq", fun=cons_wall, jac=jac_wall)])
    x = res.x; p = x.reshape(n, 2); d = p[iu[0]] - p[iu[1]]
    mind = np.sqrt((d * d).sum(1)).min(); maxr = np.sqrt((p * p).sum(1)).max()
    if mind >= 2 + 1e-9 and maxr <= b - 1e-9:
        tight = int((np.sqrt((d * d).sum(1)) < 2 + 1e-5).sum() + (np.sqrt((p * p).sum(1)) > b - 1e-5).sum())
        found.append(dict(p=p.tolist(), min_dist=float(mind), max_r=float(maxr), tight=tight))
json.dump(dict(b=b, configs=found, tries=tries), open(out, "w"))
print("b", b, "feasible configs", len(found), "of", tries, "tries; median tight constraints", int(np.median([f["tight"] for f in found])) if found else None)
