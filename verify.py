"""Check a packing certificate using exact arithmetic only (whole numbers, fractions, and intervals
with guaranteed error bounds). No rounding is trusted anywhere.

Usage:  python verify.py proofs/17.json

What is proved when every check passes. Let P be the polynomial in the certificate.
  1. P cannot be factored, and it has exactly one root x0 in the stated interval.
  2. There are points in the plane, one per circle, whose inner products are the certificate's
     expressions evaluated at x0. (The expressions satisfy the exact conditions for coming from
     points in a plane.)
  3. Every listed wall circle has its centre at distance exactly sqrt(x0) from the origin, and every
     other centre is strictly closer.
  4. Every listed touching pair has centres exactly 2 apart, and every other pair is strictly
     farther apart.
So the unit circles at those points form a valid packing inside a circle of radius R = 1 + sqrt(x0),
with exactly the listed contacts, and (R - 1)^2 is a root of P.

Loose circles (ones not pinned by contacts) are given in the certificate as a fraction combination
of two of the pinned centres. They are checked in step 5: strictly inside the outer circle and
strictly more than 2 from every other centre.
"""
import itertools
import json
import sys
from fractions import Fraction

import flint

cert = json.load(open(sys.argv[1]))
n, circles = cert["n"], cert["circles"]
P = flint.fmpz_poly([int(c) for c in cert["polynomial_constant_term_first"]])
Pq = flint.fmpq_poly([int(c) for c in cert["polynomial_constant_term_first"]])
ok = True


def check(label, passed):
    global ok
    ok = ok and passed
    print(f"   {'pass' if passed else 'FAIL'}  {label}")


def element(strings):
    fr = [Fraction(s) for s in strings]
    return flint.fmpq_poly([flint.fmpq(f.numerator, f.denominator) for f in fr])


def reduce(e):
    return e % Pq


# each inner product is stored as h with g = h / P'; divide exactly, working modulo P
g_common, inverse, _ = Pq.derivative().xgcd(Pq)
assert g_common == 1
G = {}
for key, strings in cert["inner_products_times_derivative"].items():
    i, j = (int(t) for t in key.split(","))
    G[i, j] = G[j, i] = reduce(element(strings) * inverse)
X = flint.fmpq_poly([0, 1])
zero = flint.fmpq_poly([0])

print(f"certificate for {n} circles; polynomial of degree {P.degree()}")
print("1. the polynomial")
factors = P.factor()[1]
check("cannot be factored into smaller whole-number polynomials", len(factors) == 1 and factors[0][1] == 1)
lo, hi = (Fraction(s) for s in cert["root_between"])


def at(poly, f):
    return sum(Fraction(int(c)) * f ** k for k, c in enumerate(poly.coeffs()))


check("changes sign across the stated interval (exact fractions)", at(P, lo) * at(P, hi) < 0)
flint.ctx.prec = 8 * len(str((hi - lo).denominator)) + 2000
ball = flint.arb((flint.fmpq(lo.numerator, lo.denominator) + flint.fmpq(hi.numerator, hi.denominator)) / 2,
                 flint.fmpq((hi - lo).numerator, (hi - lo).denominator))        # twice as wide as needed


def on_ball(poly):
    """Guaranteed enclosure of poly(x) for every x in the interval."""
    total = flint.arb(0)
    for c in reversed(list(poly.coeffs())):
        total = total * ball + flint.arb(flint.fmpq(c) if not isinstance(c, flint.fmpq) else c)
    return total


dP = on_ball(P.derivative())
check("is strictly increasing or decreasing on the interval, so the root there is unique", dP > 0 or dP < 0)

print("2. the inner products come from points in a plane")
a, b = cert["basis"]
det_ab = reduce(G[a, a] * G[b, b] - G[a, b] * G[a, b])
check(f"two centres ({a}, {b}) are independent: their determinant is strictly positive",
      on_ball(det_ab) > 0 and on_ball(G[a, a]) > 0)
bad = 0
for i, j in itertools.combinations_with_replacement(circles, 2):
    rhs = G[i, a] * (G[b, b] * G[a, j] - G[a, b] * G[b, j]) + G[i, b] * (G[a, a] * G[b, j] - G[a, b] * G[a, j])
    if reduce(G[i, j] * det_ab - rhs) != zero:
        bad += 1
check(f"every inner product is determined by those two centres (exact, {len(circles) * (len(circles) + 1) // 2} checks)", bad == 0)

print("3. the outer circle")
wall = set(cert["wall"])
check(f"{len(wall)} wall circles: centre at squared distance exactly x from the origin",
      all(reduce(G[i, i] - X) == zero for i in wall))
inner = [i for i in circles if i not in wall]
margins = [on_ball(reduce(X - G[i, i])) for i in inner]
check(f"{len(inner)} other circles: strictly inside", all(m > 0 for m in margins))

print("4. the circles themselves")
touch = {tuple(sorted(t)) for t in cert["touch"]}


def dist2(i, j):
    return reduce(G[i, i] + G[j, j] - 2 * G[i, j])


check(f"{len(touch)} touching pairs: centres exactly 2 apart", all(dist2(i, j) - 4 == zero for i, j in touch))
others = [(i, j) for i, j in itertools.combinations(circles, 2) if (i, j) not in touch]
gaps = [on_ball(dist2(i, j) - 4) for i, j in others]
check(f"{len(others)} other pairs: strictly more than 2 apart", all(g > 0 for g in gaps))
if gaps:
    print("      smallest gap between non-touching circles (squared distance minus 4):", min(gaps, key=lambda g: g.mid()).str(8))

loose = {int(k): [Fraction(t) for t in ab] for k, ab in cert["loose"].items()}
if loose:
    print("5. the loose circles")

    def frac(f):
        return flint.fmpq_poly([flint.fmpq(f.numerator, f.denominator)])

    for k, (al, be) in loose.items():                    # centre k = al * centre a + be * centre b
        for j in circles:
            G[k, j] = G[j, k] = reduce(frac(al) * G[a, j] + frac(be) * G[b, j])
    for k, (al, be) in loose.items():
        for m, (al2, be2) in loose.items():
            G[k, m] = reduce(frac(al * al2) * G[a, a] + frac(al * be2 + be * al2) * G[a, b] + frac(be * be2) * G[b, b])
    check(f"{len(loose)} loose circle(s): strictly inside the outer circle",
          all(on_ball(reduce(X - G[k, k])) > 0 for k in loose))
    pairs = [(k, j) for k in loose for j in list(circles) + [m for m in loose if m > k]]
    check(f"{len(pairs)} pairs involving a loose circle: strictly more than 2 apart",
          all(on_ball(dist2(k, j) - 4) > 0 for k, j in pairs))

print()
if ok:
    print(f"ALL CHECKS PASS: these {n} circles form a valid packing with (R - 1)^2 an exact root of the")
    print(f"polynomial of degree {P.degree()}. x0 = {float(lo):.12f}..., R = 1 + sqrt(x0) = {1 + float(lo) ** 0.5:.12f}...")
else:
    print("SOME CHECK FAILED: the certificate does not prove the claim.")
sys.exit(0 if ok else 1)
