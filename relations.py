"""Search whole-number drawings for exact relations between arcs, and prove each one with integers.

Setting. A circle of whole-number radius r whose centre is a whole-number distance d from the line
(0 < d < r). Its half-angle is phi = arccos(d/r); the short arc is 2*r*phi and the long arc is
2*r*(pi - phi). Only d/r matters, so we list each fraction once, in lowest terms.

Every such circle belongs to a family, named by a squarefree number m: r^2 - d^2 = m * s^2 for a
whole number s (the half-chord is s*sqrt(m)). The half-angle is the direction of the number
z = d + s*sqrt(-m).

Exactness. A relation n1*phi1 + n2*phi2 + ... = k*pi/q between circles of one family holds exactly
when the product z1^n1 * z2^n2 * ... raised to the power q is a real number. That is a statement
about whole numbers, checked below with Python integers of unlimited size: no decimals, no rounding.
Floating point is used only to shortlist candidates and to read off k.
"""
from itertools import combinations, product
from math import acos, gcd, isqrt, pi


def squarefree_split(n):
    """n = m * s^2 with m squarefree."""
    m, s, p = 1, 1, 2
    while p * p <= n:
        e = 0
        while n % p == 0:
            n //= p
            e += 1
        s *= p ** (e // 2)
        if e % 2:
            m *= p
        p += 1
    return m * n, s


def mul(u, v, m):
    return (u[0] * v[0] - m * u[1] * v[1], u[0] * v[1] + u[1] * v[0])


def power(u, n, m):
    if n < 0:
        u, n = (u[0], -u[1]), -n      # the conjugate has the opposite direction
    out = (1, 0)
    for _ in range(n):
        out = mul(out, u, m)
    return out


def exact(circles, coeffs, q, m):
    """True when sum(coeffs[i] * phi_i) is a whole multiple of pi/q, proved with integers."""
    w = (1, 0)
    for c, n in zip(circles, coeffs):
        w = mul(w, power((c["d"], c["s"]), n, m), m)
    return power(w, q, m)[1] == 0


R_MAX = 130
families = {}
for r in range(2, R_MAX + 1):
    for d in range(1, r):
        if gcd(d, r) != 1:
            continue
        m, s = squarefree_split(r * r - d * d)
        families.setdefault(m, []).append({"d": d, "r": r, "s": s, "phi": acos(d / r)})

print(f"fractions d/r in lowest terms with r <= {R_MAX}: {sum(len(v) for v in families.values())},"
      f" in {len(families)} families")
big = sorted(families, key=lambda m: -len(families[m]))[:8]
print("largest families (m: number of circles):", ", ".join(f"{m}: {len(families[m])}" for m in big))


def name(c):
    return f"{c['d']}/{c['r']}"


def as_fraction_of_pi(x, q):
    k = round(x / (pi / q))
    g = gcd(k, q)
    return f"{k // g}/{q // g} pi" if q // g > 1 else f"{k // g} pi"


def near(x, q):
    y = x / (pi / q)
    return abs(y - round(y)) < 1e-9


found = {"single": [], "pair": [], "triple": []}
for m, cs in sorted(families.items()):
    # one circle on its own: is its half-angle a rational part of a turn?
    for c in cs:
        for q in (1, 2, 3, 4, 5, 6, 8, 10, 12):
            if near(c["phi"], q) and exact([c], [1], q, m):
                found["single"].append((m, f"phi({name(c)}) = {as_fraction_of_pi(c['phi'], q)}"))
                break
    plain = [c for c in cs if not any(near(c["phi"], q) for q in (1, 2, 3, 4, 6, 12))]
    # two circles
    for a, b in combinations(plain, 2):
        for na, nb in ((1, 1), (1, -1), (2, 1), (2, -1), (1, 2), (1, -2), (3, 1), (3, -1), (1, 3), (1, -3)):
            x = na * a["phi"] + nb * b["phi"]
            if near(x, 2) and exact([a, b], [na, nb], 2, m):
                found["pair"].append((m, (na, nb), a, b, as_fraction_of_pi(x, 2)))
    # three circles, each used once
    if len(plain) <= 60:
        for a, b, c in combinations(plain, 3):
            for sb, sc in product((1, -1), repeat=2):
                x = a["phi"] + sb * b["phi"] + sc * c["phi"]
                if near(x, 2) and exact([a, b, c], [1, sb, sc], 2, m):
                    found["triple"].append((m, (1, sb, sc), a, b, c, as_fraction_of_pi(x, 2)))

print("\n1. A single circle whose half-angle is a rational part of a turn (all families):")
for m, text in found["single"]:
    print(f"   family {m}: {text}")
print("   (none other exists for any radius: this is Niven's theorem)")


def term(n, c, first):
    sign = "-" if n < 0 else ("" if first else "+")
    mag = "" if abs(n) == 1 else f"{abs(n)} "
    return f"{sign} {mag}phi({name(c)})".strip() if first else f" {sign} {mag}phi({name(c)})"


print(f"\n2. Two circles: {len(found['pair'])} exact relations found. By family:")
by = {}
for rec in found["pair"]:
    by.setdefault(rec[0], []).append(rec)
for m in sorted(by):
    recs = sorted(by[m], key=lambda t: max(t[2]["r"], t[3]["r"]))
    print(f"   family {m}: {len(recs)} relations; smallest:")
    for (_, (na, nb), a, b, rhs) in recs[:5]:
        print(f"      {term(na, a, True)}{term(nb, b, False)} = {rhs}")

print(f"\n3. Three circles, each used once: {len(found['triple'])} exact relations found. By family:")
by3 = {}
for rec in found["triple"]:
    by3.setdefault(rec[0], []).append(rec)
for m in sorted(by3):
    recs = sorted(by3[m], key=lambda t: max(t[2]["r"], t[3]["r"], t[4]["r"]))
    print(f"   family {m}: {len(recs)} relations; smallest:")
    for (_, (na, nb, nc), a, b, c, rhs) in recs[:4]:
        print(f"      {term(na, a, True)}{term(nb, b, False)}{term(nc, c, False)} = {rhs}")

# Do circles from different families ever combine?  (No exact test here: this part is numerical.)
allc = [dict(c, m=m) for m, cs in families.items() for c in cs if c["r"] <= 60
        and not any(near(c["phi"], q) for q in (1, 2, 3, 4, 6, 12))]
cross = 0
for a, b in combinations(allc, 2):
    if a["m"] == b["m"]:
        continue
    for na, nb in ((1, 1), (1, -1), (2, 1), (2, -1), (1, 2), (1, -2)):
        if near(na * a["phi"] + nb * b["phi"], 12):
            cross += 1
print(f"\n4. Pairs of circles from two different families (r <= 60, {len(allc)} circles) whose half-angles"
      f" combine to a multiple of pi/12: {cross}")

print("\n5. Two worked examples, stated as arcs:")
a, b = {"d": 3, "s": 4}, {"d": 4, "s": 3}
print("   radius 5, centres 3 and 4 from the line: phi(3/5) + phi(4/5) = pi/2 exactly:",
      exact([a, b], [1, 1], 2, 1), "-> the two short arcs together are 5*pi, one semicircle of radius 5")
t = [{"d": 3, "s": 4}, {"d": 5, "s": 12}, {"d": 33, "s": 56}]
print("   radius 65, centres 39, 25 and 33 from the line: phi(3/5) + phi(5/13) + phi(33/65) = pi exactly:",
      exact(t, [1, 1, 1], 1, 1), "-> the three short arcs together are 130*pi, one full circle of radius 65")
