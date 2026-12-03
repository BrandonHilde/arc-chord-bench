"""Shared routines for the packing scripts: find a packing, sharpen it, and describe it exactly."""
import json

import mpmath as mp
import numpy as np
from scipy.optimize import minimize


def search(n, starts=300, seed=2026, shakes=6):
    """Steps 1 and 2: random starts, each nudged until no small move shrinks the outer circle."""
    rng = np.random.default_rng(seed)
    iu = np.triu_indices(n, 1)
    grad = np.zeros(2 * n + 1)
    grad[2 * n] = 1.0

    def cons(v):
        x, y, R = v[:n], v[n:2 * n], v[2 * n]
        inside = (R - 1) ** 2 - x * x - y * y                     # each small circle inside the big one
        apart = (x[iu[0]] - x[iu[1]]) ** 2 + (y[iu[0]] - y[iu[1]]) ** 2 - 4   # no two overlap
        return np.concatenate([inside, apart])

    def cons_jac(v):
        x, y, R = v[:n], v[n:2 * n], v[2 * n]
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

    def settle(v0):
        res = minimize(lambda v: v[2 * n], v0, jac=lambda v: grad, method="SLSQP",
                       constraints=[{"type": "ineq", "fun": cons, "jac": cons_jac}],
                       bounds=[(None, None)] * (2 * n) + [(1, None)], options={"maxiter": 3000, "ftol": 1e-15})
        if cons(res.x).min() > -1e-9:
            return res.x[2 * n], res.x
        return None

    def random_start():
        R0 = 1 + 2.5 * np.sqrt(n)                       # a container much larger than needed
        pts = []
        while len(pts) < n:
            a, r = rng.uniform(0, 2 * np.pi), (R0 - 1) * np.sqrt(rng.uniform())
            p = np.array([r * np.cos(a), r * np.sin(a)])
            if all(np.hypot(*(p - q)) >= 2.05 for q in pts):
                pts.append(p)
        pts = np.array(pts)
        return np.concatenate([pts[:, 0], pts[:, 1], [R0]])

    results = []
    for _ in range(starts):
        got = settle(random_start())
        if got is None:
            continue
        for _ in range(shakes):                         # shake the settled arrangement, keep any improvement
            v = got[1].copy()
            v[:2 * n] += rng.normal(0, 0.35, 2 * n)
            v[2 * n] += 1.5
            again = settle(v)
            if again is not None and again[0] < got[0] - 1e-9:
                got = again
        results.append(got)
    results.sort(key=lambda t: t[0])
    levels = []
    for r, _ in results:
        if not levels or r - levels[-1][0] > 1e-6:
            levels.append([float(r), 1])
        else:
            levels[-1][1] += 1
    R, v = results[0]
    return {"n": n, "starts": starts, "seed": seed, "settled": len(results), "levels": levels,
            "R": float(R), "x": [float(t) for t in v[:n]], "y": [float(t) for t in v[n:2 * n]]}


def contacts(state, tol=1e-7):
    """Which circles touch the outer circle and each other; rotate so one wall circle sits on the x-axis."""
    n, R = state["n"], state["R"]
    x, y = np.array(state["x"]), np.array(state["y"])
    wall = [i for i in range(n) if (R - 1) - np.hypot(x[i], y[i]) < tol]
    touch = [(i, j) for i in range(n) for j in range(i + 1, n) if np.hypot(x[i] - x[j], y[i] - y[j]) - 2 < tol]
    deg = [0] * n
    for i in wall:
        deg[i] += 1
    for i, j in touch:
        deg[i] += 1
        deg[j] += 1
    loose = [i for i in range(n) if deg[i] < 2]
    anchor = wall[0]
    theta = float(np.arctan2(y[anchor], x[anchor]))
    c, s = np.cos(-theta), np.sin(-theta)
    X, Y = c * x - s * y, s * x + c * y
    state.update(x=[float(t) for t in X], y=[float(t) for t in Y], wall=wall, touch=[list(t) for t in touch],
                 loose=loose, anchor=anchor)
    return state


def system(state):
    fixed = [i for i in range(state["n"]) if i not in state["loose"]]
    unknowns = [("R", None)] + [("x", i) for i in fixed] + [("y", i) for i in fixed if i != state["anchor"]]
    eq_wall = [i for i in state["wall"] if i in fixed]
    eq_touch = [(i, j) for i, j in state["touch"] if i in fixed and j in fixed]
    return fixed, unknowns, eq_wall, eq_touch


def sharpen(state, digits):
    """Step 3: Newton's method on the touching conditions, to the number of digits asked for.

    Returns (R, {circle: (x, y)}, largest leftover). Works whether there are as many equations as
    unknowns, more (least squares) or fewer (smallest step)."""
    fixed, unknowns, eq_wall, eq_touch = system(state)
    col = {key: k for k, key in enumerate(unknowns)}
    n_eq, n_un = len(eq_wall) + len(eq_touch), len(unknowns)
    anchor = state["anchor"]
    u = [mp.mpf(state["R"])] + [mp.mpf(state[kind][i]) for kind, i in unknowns[1:]]

    def unpack(u):
        px = {i: u[col[("x", i)]] for i in fixed}
        py = {i: (mp.mpf(0) if i == anchor else u[col[("y", i)]]) for i in fixed}
        return u[0], px, py

    def residuals(u):
        R, px, py = unpack(u)
        return ([(R - 1) ** 2 - px[i] ** 2 - py[i] ** 2 for i in eq_wall]
                + [(px[i] - px[j]) ** 2 + (py[i] - py[j]) ** 2 - 4 for i, j in eq_touch])

    prec = 30
    while True:
        prec = min(2 * prec, digits + 30)
        mp.mp.dps = prec
        for _ in range(8):
            R, px, py = unpack(u)
            F = mp.matrix(residuals(u))
            J = mp.zeros(n_eq, n_un)
            for row, i in enumerate(eq_wall):
                J[row, 0] = 2 * (R - 1)
                J[row, col[("x", i)]] = -2 * px[i]
                if i != anchor:
                    J[row, col[("y", i)]] = -2 * py[i]
            for row, (i, j) in enumerate(eq_touch, start=len(eq_wall)):
                dx, dy = px[i] - px[j], py[i] - py[j]
                J[row, col[("x", i)]], J[row, col[("x", j)]] = 2 * dx, -2 * dx
                if i != anchor:
                    J[row, col[("y", i)]] = 2 * dy
                if j != anchor:
                    J[row, col[("y", j)]] = -2 * dy
            if n_eq == n_un:
                step = mp.lu_solve(J, -F)
            elif n_eq > n_un:
                step = mp.lu_solve(J.T * J, -(J.T * F))
            else:
                step = J.T * mp.lu_solve(J * J.T, -F)
            u = [a + b for a, b in zip(u, step)]
            if mp.norm(step) < mp.mpf(10) ** (-(prec * 2 // 3)):
                break
        if prec == digits + 30:
            break
    left = max(abs(t) for t in residuals(u))
    R, px, py = unpack(u)
    return R, {i: (px[i], py[i]) for i in fixed}, left


def find_polynomial(value, digits, degrees):
    """A whole-number polynomial with value as a root, by lattice reduction (LLL), or None.

    Three quarters of the digits are used to find candidates; the rest are held back to test them.
    Returns (coefficients with the constant term first, digits of cancellation) for the smallest
    polynomial that cannot be factored further."""
    import flint
    use = digits * 3 // 4
    scale = mp.mpf(10) ** use
    for degree in degrees:
        powers = [mp.mpf(1)]
        for _ in range(degree):
            powers.append(powers[-1] * value)
        rows = [[int(j == i) for j in range(degree + 1)] + [int(mp.nint(scale * powers[i]))] for i in range(degree + 1)]
        reduced = flint.fmpz_mat(rows).lll()

        def cancel(co):
            terms = [c * p for c, p in zip(co, powers)]
            total, largest = abs(sum(terms)), max(abs(t) for t in terms)
            return digits if total == 0 else float(mp.log10(largest / total))

        good = []
        for i in range(degree + 1):
            co = [int(reduced[i, j]) for j in range(degree + 1)]
            if any(co) and cancel(co) > use + (digits - use) / 2:
                good.append(co)
        if not good:
            continue
        common = flint.fmpz_poly(good[0])
        for co in good[1:]:
            common = common.gcd(flint.fmpz_poly(co))
        for factor, _ in common.factor()[1]:
            co = [int(t) for t in factor.coeffs()]
            if cancel(co) > use + (digits - use) / 2:
                if co[-1] < 0:
                    co = [-c for c in co]
                return co, cancel(co)
    return None


def in_terms_of_radius(co):
    """Turn a polynomial in x = (R - 1)^2 into the polynomials in R it splits into."""
    import flint
    q = flint.fmpz_poly(co)(flint.fmpz_poly([1, -2, 1]))
    return [[int(t) for t in f.coeffs()] for f, _ in q.factor()[1]]


def show(co, name="R"):
    terms = " ".join(f"{'+' if c > 0 else '-'} {abs(c)}" + (f" {name}^{k}" if k > 1 else f" {name}" if k == 1 else "")
                     for k, c in reversed(list(enumerate(co))) if c)
    return terms.lstrip("+ ") + " = 0"


def save(state, path):
    json.dump(state, open(path, "w"), indent=1)


def load(path):
    return json.load(open(path))
