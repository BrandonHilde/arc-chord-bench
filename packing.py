"""Apply the nudge-and-extrapolate method to a packing problem: fitting n unit circles into the
smallest possible circle.

For n = 15 the best arrangement known was found by Pirl in 1969. For fifty years nobody could prove
it was the best possible; a computer-assisted proof for n = 15, 16, 17, 18 and 20 was posted in
October 2026 (see the README). This script does not prove anything: it finds arrangements and
describes them exactly.

Method, in the same three steps as the drawing tool:
  1. start from a random arrangement;
  2. move the circles a little at a time, keeping every move that shrinks the outer circle without
     making circles overlap (a standard constrained optimiser does the nudging);
  3. sharpen the best arrangement found to many digits with Newton's method on its touching pairs,
     then test whether the answer is a recognisable exact number.

Usage:  python packing.py [n] [random starts] [largest polynomial degree to try] [digits]
        defaults: 15 circles, 300 starts, degree 30, 1500 digits
"""
import sys
import numpy as np
from scipy.optimize import minimize
import mpmath as mp

n = int(sys.argv[1]) if len(sys.argv) > 1 else 15
starts = int(sys.argv[2]) if len(sys.argv) > 2 else 300
rng = np.random.default_rng(2026)
iu = np.triu_indices(n, 1)


def unpack(v):
    return v[:n], v[n:2 * n], v[2 * n]


def cons(v):
    x, y, R = unpack(v)
    inside = (R - 1) ** 2 - x * x - y * y                     # each small circle inside the big one
    apart = (x[iu[0]] - x[iu[1]]) ** 2 + (y[iu[0]] - y[iu[1]]) ** 2 - 4   # no two overlap
    return np.concatenate([inside, apart])


def cons_jac(v):
    x, y, R = unpack(v)
    J = np.zeros((n + len(iu[0]), 2 * n + 1))
    r = np.arange(n)
    J[r, r] = -2 * x
    J[r, n + r] = -2 * y
    J[r, 2 * n] = 2 * (R - 1)
    k = n + np.arange(len(iu[0]))
    dx, dy = x[iu[0]] - x[iu[1]], y[iu[0]] - y[iu[1]]
    J[k, iu[0]], J[k, iu[1]] = 2 * dx, -2 * dx
    J[k, n + iu[0]], J[k, n + iu[1]] = 2 * dy, -2 * dy
    return J


grad = np.zeros(2 * n + 1)
grad[2 * n] = 1.0
def settle(v0):
    """Nudge an arrangement until no small move shrinks the outer circle. Returns (R, arrangement) or None."""
    res = minimize(lambda v: v[2 * n], v0, jac=lambda v: grad, method="SLSQP",
                   constraints=[{"type": "ineq", "fun": cons, "jac": cons_jac}],
                   bounds=[(None, None)] * (2 * n) + [(1, None)], options={"maxiter": 3000, "ftol": 1e-15})
    if cons(res.x).min() > -1e-9:
        return res.x[2 * n], res.x
    return None


def random_start():
    """A loose arrangement with no overlaps, inside a container much larger than needed."""
    R0 = 1 + 2.5 * np.sqrt(n)
    pts = []
    while len(pts) < n:
        a, r = rng.uniform(0, 2 * np.pi), (R0 - 1) * np.sqrt(rng.uniform())
        p = np.array([r * np.cos(a), r * np.sin(a)])
        if all(np.hypot(*(p - q)) >= 2.05 for q in pts):
            pts.append(p)
    pts = np.array(pts)
    return np.concatenate([pts[:, 0], pts[:, 1], [R0]])


results = []
for s in range(starts):
    got = settle(random_start())
    if got is None:
        continue
    # shake the settled arrangement a few times and keep any improvement
    for _ in range(6):
        v = got[1].copy()
        v[:2 * n] += rng.normal(0, 0.35, 2 * n)
        v[2 * n] += 1.5
        again = settle(v)
        if again is not None and again[0] < got[0] - 1e-9:
            got = again
    results.append(got)
results.sort(key=lambda t: t[0])
print(f"n = {n}: {starts} random starts, {len(results)} settled into a valid packing")
vals = np.array([r for r, _ in results])
levels = []
for r in vals:
    if not levels or r - levels[-1][0] > 1e-6:
        levels.append([r, 1])
    else:
        levels[-1][1] += 1
print("distinct outer radii reached (radius: how many starts ended there), smallest first:")
for r, c in levels[:8]:
    print(f"   {r:.10f}: {c}")
if len(levels) > 8:
    print(f"   ... and {len(levels) - 8} larger ones")

# ---- step 3: sharpen the best arrangement to 50 digits ----
bestR, v = results[0]
x, y, R = unpack(v)
tol = 1e-7
wall = [i for i in range(n) if (R - 1) - np.hypot(x[i], y[i]) < tol]
touch = [(i, j) for i in range(n) for j in range(i + 1, n) if np.hypot(x[i] - x[j], y[i] - y[j]) - 2 < tol]
deg = np.zeros(n, int)
for i in wall:
    deg[i] += 1
for i, j in touch:
    deg[i] += 1
    deg[j] += 1
loose = [i for i in range(n) if deg[i] < 2]
print(f"\nbest arrangement: {len(wall)} circles touch the outer circle, {len(touch)} pairs touch each other,"
      f" {len(loose)} circle(s) can still rattle")

mp.mp.dps = 60
fixed = [i for i in range(n) if i not in loose]
anchor = wall[0]                                   # remove the freedom to rotate the whole picture
theta = float(np.arctan2(y[anchor], x[anchor]))
c, s_ = np.cos(-theta), np.sin(-theta)
X, Y = c * x - s_ * y, s_ * x + c * y              # rotate so the anchor circle sits on the x-axis
unknowns = [("R", None)] + [("x", i) for i in fixed] + [("y", i) for i in fixed if i != anchor]
eqs_wall = [i for i in wall if i in fixed]
eqs_touch = [(i, j) for i, j in touch if i in fixed and j in fixed]


def residuals(*u):
    val = {"R": u[0]}
    px, py = {}, {anchor: mp.mpf(0)}
    k = 1
    for kind, i in unknowns[1:]:
        (px if kind == "x" else py)[i] = u[k]
        k += 1
    out = [(val["R"] - 1) ** 2 - px[i] ** 2 - py[i] ** 2 for i in eqs_wall]
    out += [(px[i] - px[j]) ** 2 + (py[i] - py[j]) ** 2 - 4 for i, j in eqs_touch]
    return out


start = [mp.mpf(R)] + [mp.mpf(float(X[i])) if kind == "x" else mp.mpf(float(Y[i])) for kind, i in unknowns[1:]]
n_eq, n_un = len(eqs_wall) + len(eqs_touch), len(unknowns)
print(f"contact equations: {n_eq}, unknowns: {n_un}")


def sharpen(u0, digits):
    """Newton's method on the contact equations (least squares when there are spare equations)."""
    mp.mp.dps = digits + 20
    u = mp.matrix([mp.mpf(t) for t in u0])
    h = mp.mpf(10) ** (-(digits // 2))
    for _ in range(60):
        F = mp.matrix(residuals(*u))
        J = mp.matrix(n_eq, n_un)
        for a in range(n_un):
            up = u.copy()
            up[a] += h
            Fp = mp.matrix(residuals(*up))
            um = u.copy()
            um[a] -= h
            Fm = mp.matrix(residuals(*um))
            for b in range(n_eq):
                J[b, a] = (Fp[b] - Fm[b]) / (2 * h)
        step = mp.lu_solve(J, -F) if n_eq == n_un else mp.lu_solve(J.T * J, -(J.T * F))
        u += step
        if mp.norm(step) < mp.mpf(10) ** (-digits):
            break
    return u, max(abs(t) for t in residuals(*u))


sharp = None
if n_eq >= n_un:
    try:
        u, left = sharpen(start, 50)
        sharp = u[0]
        print("largest leftover in the contact equations:", mp.nstr(left, 5))
    except Exception as exc:                        # report honestly if the sharpening fails
        print("sharpening failed:", exc)
else:
    print("fewer contacts than unknowns: this arrangement is not rigid, so it is left unsharpened")

print(f"\nouter radius from the optimiser : {bestR:.12f}")
if sharp is not None:
    print("outer radius sharpened          :", mp.nstr(sharp, 45))
if n == 15:
    pirl = 1 + mp.sqrt(6 + 2 / mp.sqrt(5) + 4 * mp.sqrt(1 + 2 / mp.sqrt(5)))
    print("Pirl's 1969 value, exact formula:", mp.nstr(pirl, 45))
    print("   formula: 1 + sqrt(6 + 2/sqrt(5) + 4*sqrt(1 + 2/sqrt(5)))")
    if sharp is not None:
        print("difference                      :", mp.nstr(sharp - pirl, 5))
    better = [r for r, _ in results if r < float(pirl) - 1e-7]
    print(f"starts that beat Pirl's value   : {len(better)}")

# ---- step 4: is the sharpened radius an exact algebraic number? ----
# Push the same contact equations to many more digits, then look for a whole-number polynomial that
# the radius satisfies. Finding one turns a decimal into an exact description.
#
# The search uses lattice reduction (LLL). Three quarters of the digits are used to find a candidate
# and the last quarter are held back to test it. A candidate is accepted only if it is still zero on
# the held-back digits and its coefficients are far smaller than a chance fit would need.
max_degree = int(sys.argv[3]) if len(sys.argv) > 3 else 30
digits = int(sys.argv[4]) if len(sys.argv) > 4 else 1500


def find_polynomial(value, degree, digits):
    """Coefficients (constant term first) of a polynomial of this degree with value as a root, or None."""
    import flint
    use = digits * 3 // 4
    powers = [mp.mpf(1)]
    for _ in range(degree):
        powers.append(powers[-1] * value)
    scale = mp.mpf(10) ** use
    rows = [[int(j == i) for j in range(degree + 1)] + [int(mp.nint(scale * powers[i]))] for i in range(degree + 1)]
    reduced = flint.fmpz_mat(rows).lll()
    for i in range(degree + 1):
        co = [int(reduced[i, j]) for j in range(degree + 1)]
        size = len(str(max(abs(c) for c in co)))
        leftover = abs(sum(c * p for c, p in zip(co, powers)))
        if leftover < mp.mpf(10) ** (-(digits - 30 - size)) and size < use / (degree + 1) / 2:
            if co[-1] < 0:
                co = [-c for c in co]
            return co, leftover
    return None


if sharp is not None and max_degree > 0:
    u, left = sharpen(u, digits)
    mp.mp.dps = digits + 20
    Rbig = u[0]
    found = None
    for degree in range(2, max_degree + 1):
        found = find_polynomial(Rbig, degree, digits)
        if found:
            break
    if found:
        co, leftover = found
        terms = " ".join(f"{'+' if c > 0 else '-'} {abs(c)}" + (f" R^{k}" if k > 1 else " R" if k == 1 else "")
                         for k, c in reversed(list(enumerate(co))) if c)
        print(f"\nexact description: R is a root of a polynomial of degree {degree} with whole-number coefficients:")
        print("   " + terms.lstrip("+ ") + " = 0")
        print(f"   leftover when R ({digits} digits) is put in:", mp.nstr(leftover, 5))
        print(f"   found from the first {digits * 3 // 4} digits, then confirmed on the remaining {digits - digits * 3 // 4}")
    else:
        print(f"\nno polynomial of degree up to {max_degree} fits the radius at {digits} digits")
