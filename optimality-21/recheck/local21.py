"""Independent exact check of the local step in the claimed optimality proof for 21 circles.

Data taken from the author's archive: the rational nominal coordinates (upper_certificate.json) and
the rational matrix M (local_exact_data.json).  Everything else is recomputed here in exact
arithmetic with my own code, including which pairs of circles touch.

What is checked (all strict inequalities between exact rationals):
 1. The system F(z) = 0 (26 touching pairs, 11 outer points on the boundary; 37 equations, 37 unknowns)
    has exactly one solution z* in the ball |z - x| <= 1e-18, by contraction of z -> z - M F(z).
 2. z* is a real packing of 21 circles: all other pairs are strictly more than 2 apart.
 3. For every z in the ball |z - x| <= 1e-5 with F_i(z) >= 0 for the 26 pair equations and
    F_i(z) = 0 for the 11 boundary equations:  b(z) >= b(z*).
"""
import json
from fractions import Fraction as Fr
from itertools import combinations

z = json.load(open("../their-archive/upper_certificate.json")); Dn = z["denominator"]
P = [(Fr(x, Dn), Fr(y, Dn)) for x, y in z["coordinates"]]            # 0..6 inner, 7..18 outer chain, 19 loose outer, 20 centre
data = json.load(open("../their-archive/local_exact_data.json"))
x = [Fr(v) for v in data["x"]]; M = [[Fr(v) for v in row] for row in data["M"]]; n = 37
bnom = P[7][0]; assert P[7][1] == 0

# unknowns: inner i -> (2i, 2i+1); outer 7 = (b, 0); outer j in 8..18 -> (14 + 2(j-8), +1); b -> 36
def var(i, c):
    if i < 7: return 2 * i + c
    if i == 7: return 36 if c == 0 else None
    return 14 + 2 * (i - 8) + c
assert x == [P[i][c] for i in range(7) for c in (0, 1)] + [P[j][c] for j in range(8, 19) for c in (0, 1)] + [bnom]

# touching pairs found from the coordinates themselves (not from the author's list)
d2 = lambda a, b: (a[0] - b[0]) ** 2 + (a[1] - b[1]) ** 2
touch = [(i, j) for i, j in combinations(range(19), 2) if abs(d2(P[i], P[j]) - 4) < Fr(1, 10 ** 12)]
theirs = sorted([tuple(sorted(e)) for e in z["contacts_inner"]] + [tuple(sorted((i, j + 7))) for i, j in z["contacts_outer"]] + [(i, i + 1) for i in range(7, 18)])
assert sorted(touch) == theirs and len(touch) == 26, (len(touch), "touching pairs differ from the author's list")
# M's columns follow the author's order of equations, so list my pairs in that order (same set, checked above)
touch = [tuple(sorted(e)) for e in z["contacts_inner"]] + [tuple(sorted((i, j + 7))) for i, j in z["contacts_outer"]] + [(i, i + 1) for i in range(7, 18)]
onbd = [j for j in range(8, 19)]
assert all(abs(P[j][0] ** 2 + P[j][1] ** 2 - bnom ** 2) < Fr(1, 10 ** 12) for j in onbd)

def point(zv, i):
    return tuple((zv[var(i, c)] if var(i, c) is not None else Fr(0)) for c in (0, 1))
def F(zv):
    out = [d2(point(zv, i), point(zv, j)) - 4 for i, j in touch]
    out += [point(zv, j)[0] ** 2 + point(zv, j)[1] ** 2 - zv[36] ** 2 for j in onbd]
    return out
def J(zv):
    rows = []
    for i, j in touch:
        row = [Fr(0)] * n; a, b = point(zv, i), point(zv, j)
        for c in (0, 1):
            g = 2 * (a[c] - b[c])
            if var(i, c) is not None: row[var(i, c)] += g
            if var(j, c) is not None: row[var(j, c)] -= g
        rows.append(row)
    for j in onbd:
        row = [Fr(0)] * n; a = point(zv, j)
        row[var(j, 0)] += 2 * a[0]; row[var(j, 1)] += 2 * a[1]; row[36] -= 2 * zv[36]
        rows.append(row)
    return rows
# F is quadratic, so J is linear in z; check the Jacobian against exact differences of F
import random
random.seed(1); zt = [Fr(random.randint(-9, 9), 7) for _ in range(n)]; Jt = J(zt); F0 = F(zt)
for v in range(n):
    e = zt[:]; e[v] += 1; e2 = zt[:]; e2[v] -= 1
    assert [(a - b) / 2 for a, b in zip(F(e), F(e2))] == [row[v] for row in Jt]        # exact for quadratics

mul = lambda A, Bm: [[sum(a * b for a, b in zip(row, col)) for col in zip(*Bm)] for row in A]
ninf = lambda A: max(sum(abs(v) for v in row) for row in A)
ident_err = lambda A: ninf([[(1 if i == j else 0) - v for j, v in enumerate(row)] for i, row in enumerate(A)])
Jx = J(x); Fx = F(x)
normM = ninf(M); EL = ident_err(mul(M, Jx)); ER = ident_err(mul(Jx, M)); res = max(abs(sum(a * b for a, b in zip(row, Fx))) for row in M)
# Lipschitz constant of z -> J(z) in the row-sum norm: change every unknown by at most 1 and bound each row's change
L = 0
for r in range(n):
    tot = Fr(0)
    for v in range(n):                      # |dJ[r][v]| <= sum_w |d^2 F_r / dv dw|, the second derivatives are constants
        e = [Fr(0)] * n; e[v] = Fr(1)
        col = [J([a + b for a, b in zip(zt, e)])[r][w] - Jt[r][w] for w in range(n)]
        tot += sum(abs(c) for c in col)
    L = max(L, tot)
print("touching pairs recomputed from coordinates: 26, same as the author's list")
print(f"|M| = {float(normM):.6f}  |I-MJ| = {float(EL):.3e}  |I-JM| = {float(ER):.3e}  |M F(x)| = {float(res):.3e}  Lipschitz L = {L}")

# 1. unique root in the small ball
rho = Fr(1, 10 ** 18); eta = EL + normM * L * rho
assert eta < 1 and res + eta * rho <= rho
print("1. unique root z* within 1e-18 of x: certified")

# 2. z* is a packing.  Loose outer circle: at distance b* in a fixed rational direction; centre at the origin.
t = Fr(P[19][1], bnom + P[19][0]); u = ((1 - t * t) / (1 + t * t), 2 * t / (1 + t * t)); assert u[0] ** 2 + u[1] ** 2 == 1
pts = [point(x, i) for i in range(19)] + [(bnom * u[0], bnom * u[1]), (Fr(0), Fr(0))]
gaps = []
for i, j in combinations(range(21), 2):
    if (i, j) in touch: continue
    lowd = sum(max(Fr(0), abs(a - b) - 2 * rho) ** 2 for a, b in zip(pts[i], pts[j]))   # every coordinate moves < rho
    gaps.append(lowd - 4)
assert min(gaps) > 0 and len(gaps) == 210 - 26
assert all((abs(p[0]) + rho) ** 2 + (abs(p[1]) + rho) ** 2 < (bnom - rho) ** 2 for p in pts[:7])
print(f"2. z* is a packing: {len(gaps)} non-touching pairs, smallest squared-distance surplus {float(min(gaps)):.4f} > 0")

# 3. local minimum on the ball of radius eps
eps = Fr(1, 10 ** 5); etaR = ER + normM * L * eps; w = M[36]
slack = sum(abs(v) for v in w) * etaR / (1 - etaR)
assert etaR < 1 and min(w[:26]) > slack
print(f"3. local minimum on the ball of radius 1e-5: smallest multiplier {float(min(w[:26])):.6f} > error bound {float(slack):.6f}: certified")
print(f"radius of the packing: 1 + b*, with |b* - {float(bnom):.15f}| <= 1e-18")
