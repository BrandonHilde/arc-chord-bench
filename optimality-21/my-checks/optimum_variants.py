"""Variants of the best-known 21-packing (their rational coordinates): move the loose central disk and the
loose outer disk around inside their free regions.  All are real packings inside radius 4.2523174751."""
import json, sys, numpy as np
z = json.load(open(sys.argv[1])); D = z["denominator"]; P = np.array([[x / D, y / D] for x, y in z["coordinates"]])
b = 4.2523174751; rng = np.random.default_rng(5); out = []
def ok(Q):
    d = np.sqrt(((Q[:, None] - Q[None]) ** 2).sum(-1)) + 9 * np.eye(21)
    return d.min() >= 2 - 1e-13 and np.hypot(Q[:, 0], Q[:, 1]).max() <= b
assert ok(P)
while len(out) < 300:
    Q = P.copy()
    Q[20] = rng.uniform(-0.45, 0.45, 2)                      # central disk
    a = np.arctan2(P[19, 1], P[19, 0]) + rng.uniform(-0.2, 0.2); rr = rng.uniform(3.4, b)
    if rng.uniform() < 0.5: rr = b * (1 - 1e-12)
    Q[19] = [rr * np.cos(a), rr * np.sin(a)]                  # loose outer disk
    if rng.uniform() < 0.5: Q[:, 1] *= -1                    # mirror image
    t = rng.uniform(0, 2 * np.pi); R = np.array([[np.cos(t), -np.sin(t)], [np.sin(t), np.cos(t)]]); Q = Q @ R.T
    if ok(Q): out.append(dict(p=Q.tolist()))
json.dump(dict(b=b, configs=out), open(sys.argv[2], "w")); print("variants of the optimum:", len(out))
