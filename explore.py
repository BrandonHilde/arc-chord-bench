"""Arc-versus-chord ratios for a line crossing circles, under whole-number rules.

Rules: a circle has whole-number centre (a, b) and whole-number radius r; a line passes through two
whole-number points. The line meets the circle in two points P and Q. We compare the straight
distance |PQ| (the chord) with the distance along the circle (the arc), the short way and the long way.

Everything below is either exact rational arithmetic (fractions) or 60-300 digit floating point (mpmath).
"""
from fractions import Fraction
from math import gcd, isqrt
import itertools
import mpmath as mp

mp.mp.dps = 60


# ---------------------------------------------------------------------------------------------
# 1. The ratio depends on one number only: t = (distance from centre to line) / radius.
# ---------------------------------------------------------------------------------------------
def ratio_short(t):
    """Arc/chord the short way round, for 0 <= t < 1."""
    return mp.acos(t) / mp.sqrt(1 - t * t)


def ratio_long(t):
    """Arc/chord the long way round."""
    return mp.acos(-t) / mp.sqrt(1 - t * t)


def t_squared(a, b, r, p1, p2):
    """Exact t^2 for circle (a, b, r) and the line through whole-number points p1, p2."""
    (x1, y1), (x2, y2) = p1, p2
    A, B = y2 - y1, x1 - x2
    C = -(A * x1 + B * y1)
    return Fraction((A * a + B * b + C) ** 2, (A * A + B * B) * r * r)


def direct_ratio(a, b, r, p1, p2):
    """Arc/chord computed the long-hand way from the two intersection points (a check on the formula)."""
    (x1, y1), (x2, y2) = [(mp.mpf(u), mp.mpf(v)) for u, v in (p1, p2)]
    dx, dy = x2 - x1, y2 - y1
    # points x1 + s*dx, y1 + s*dy on the circle: quadratic in s
    qa = dx * dx + dy * dy
    qb = 2 * (dx * (x1 - a) + dy * (y1 - b))
    qc = (x1 - a) ** 2 + (y1 - b) ** 2 - r * r
    disc = qb * qb - 4 * qa * qc
    if disc <= 0:
        return None
    s1, s2 = (-qb - mp.sqrt(disc)) / (2 * qa), (-qb + mp.sqrt(disc)) / (2 * qa)
    P = (x1 + s1 * dx, y1 + s1 * dy)
    Q = (x1 + s2 * dx, y1 + s2 * dy)
    chord = mp.sqrt((P[0] - Q[0]) ** 2 + (P[1] - Q[1]) ** 2)
    ang = abs(mp.atan2(P[1] - b, P[0] - a) - mp.atan2(Q[1] - b, Q[0] - a))
    if ang > mp.pi:
        ang = 2 * mp.pi - ang
    return r * ang / chord, r * (2 * mp.pi - ang) / chord


def squarefree_part(n):
    s, d = 1, 2
    while d * d <= n:
        e = 0
        while n % d == 0:
            n //= d
            e += 1
        if e % 2:
            s *= d
        d += 1
    return s * n


def prime_factors(n):
    out, d = [], 2
    while d * d <= n:
        if n % d == 0:
            out.append(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        out.append(n)
    return out


print("=" * 100)
print("1. CHECK THE FORMULA, THEN LIST WHAT THE RULES PRODUCE")
print("=" * 100)
N = 4  # whole-number points with coordinates from -N to N
pts = [(x, y) for x in range(-N, N + 1) for y in range(-N, N + 1)]
values = {}  # t^2 -> example configuration
worst = mp.mpf(0)
checked = 0
for r in range(1, 7):
    for (a, b) in [(0, 0), (1, 0), (2, 1)]:
        for p1, p2 in itertools.combinations(pts, 2):
            t2 = t_squared(a, b, r, p1, p2)
            if t2 >= 1:
                continue  # the line misses the circle or only touches it
            if t2 not in values:
                values[t2] = (a, b, r, p1, p2)
                t = mp.sqrt(mp.mpf(t2.numerator) / t2.denominator)
                d = direct_ratio(a, b, r, p1, p2)
                worst = max(worst, abs(d[0] - ratio_short(t)), abs(d[1] - ratio_long(t)))
                checked += 1
print(f"distinct values of t^2 found: {len(values)};  formula checked against direct geometry on all "
      f"{checked}: largest disagreement {mp.nstr(worst, 3)}")

# Which t^2 can occur at all?  Prediction: exactly the rationals whose squarefree part (numerator
# times denominator) has only the prime 2 and primes of the form 4k+1.
bad = [t2 for t2 in values if t2 != 0 and any(p % 4 == 3 for p in prime_factors(squarefree_part(t2.numerator * t2.denominator)))]
print(f"values of t^2 that break the predicted rule (a prime 4k+3 in the squarefree part): {len(bad)}")
print(f"is t^2 = 3/4 (the 30-degree case) among them? {Fraction(3, 4) in values}")
print(f"is t^2 = 1/4 among them? {Fraction(1, 4) in values};  t^2 = 1/2? {Fraction(1, 2) in values};  t^2 = 0? {Fraction(0) in values}")

print("\nSmallest configurations and their ratios (short way, long way):")
simple = sorted(values, key=lambda q: (q.denominator, q.numerator))[:14]
for t2 in simple:
    t = mp.sqrt(mp.mpf(t2.numerator) / t2.denominator)
    a, b, r, p1, p2 = values[t2]
    print(f"  t^2 = {str(t2):>6}   short {mp.nstr(ratio_short(t), 12):>15}   long {mp.nstr(ratio_long(t), 12):>15}"
          f"   e.g. centre ({a},{b}) radius {r}, line through {p1} and {p2}")

print("\n" + "=" * 100)
print("2. WHEN IS THE RATIO A NEAT MULTIPLE OF PI?")
print("=" * 100)
# arccos(t)/pi rational with small denominator?
neat = []
for t2 in values:
    t = mp.sqrt(mp.mpf(t2.numerator) / t2.denominator)
    x = mp.acos(t) / mp.pi
    for den in range(1, 61):
        if abs(x * den - mp.nint(x * den)) < mp.mpf(10) ** (-40):
            neat.append((t2, Fraction(int(mp.nint(x * den)), den)))
            break
print("configurations whose half-angle is a rational multiple of pi (denominator up to 60):")
for t2, frac in sorted(neat):
    t = mp.sqrt(mp.mpf(t2.numerator) / t2.denominator)
    print(f"  t^2 = {str(t2):>4}: half-angle = {frac} of pi;  short ratio = {mp.nstr(ratio_short(t), 15)},"
          f" long ratio = {mp.nstr(ratio_long(t), 15)}")
print(f"  (out of {len(values)} distinct configurations)")
print("  closed forms: pi/2 = %s;  2pi/(3 sqrt3) = %s;  4pi/(3 sqrt3) = %s;  pi/(2 sqrt2) = %s;  3pi/(2 sqrt2) = %s" % (
    mp.nstr(mp.pi / 2, 15), mp.nstr(2 * mp.pi / (3 * mp.sqrt(3)), 15), mp.nstr(4 * mp.pi / (3 * mp.sqrt(3)), 15),
    mp.nstr(mp.pi / (2 * mp.sqrt(2)), 15), mp.nstr(3 * mp.pi / (2 * mp.sqrt(2)), 15)))

print("\n" + "=" * 100)
print("3. THE PATTERN: ARCS ADD UP LIKE LOGARITHMS")
print("=" * 100)
mp.mp.dps = 80
names = ["pi", "acos(3/5)", "acos(5/13)", "acos(8/17)", "acos(33/65)", "acos(63/65)", "acos(7/25)", "acos(13/85)"]
vals = [mp.pi, mp.acos(mp.mpf(3) / 5), mp.acos(mp.mpf(5) / 13), mp.acos(mp.mpf(8) / 17), mp.acos(mp.mpf(33) / 65),
        mp.acos(mp.mpf(63) / 65), mp.acos(mp.mpf(7) / 25), mp.acos(mp.mpf(13) / 85)]


def relation(idx):
    rel = mp.pslq([vals[i] for i in idx], maxcoeff=1000, maxsteps=100000)
    if rel is None:
        return "no whole-number relation with coefficients up to 1000"
    return " + ".join(f"({c})*{names[i]}" for c, i in zip(rel, idx) if c) + " = 0"


print("building blocks  pi, acos(3/5), acos(5/13), acos(8/17):", relation([0, 1, 2, 3]))
print("acos(33/65) in terms of the blocks:", relation([0, 1, 2, 4]))
print("acos(63/65) in terms of the blocks:", relation([0, 1, 2, 5]))
print("acos(7/25)  in terms of the blocks:", relation([0, 1, 6]))
print("acos(13/85) in terms of the blocks:", relation([0, 1, 3, 7]))

print("\n" + "=" * 100)
print("4. A CLAIM THAT COULD FAIL: CAN THE NUMBER e BE PRODUCED?")
print("=" * 100)
mp.mp.dps = 320
x0 = mp.findroot(lambda x: x - mp.e * mp.sin(x), mp.mpf("2.2"))
t0 = mp.cos(x0)
print("the only half-angle with arc/chord = e is x0 =", mp.nstr(x0, 30), " (", mp.nstr(mp.degrees(x0), 12), "degrees )")
print("it needs t = cos(x0) =", mp.nstr(t0, 30), "  and t^2 =", mp.nstr(t0 * t0, 30))
print("check: acos(t)/sqrt(1-t^2) - e =", mp.nstr(mp.acos(t0) / mp.sqrt(1 - t0 * t0) - mp.e, 5))


def cf_test(x, digits_trusted=280):
    """Continued fraction of x. A rational x would show up as an astronomically large term."""
    terms, y = [], x
    p0, q0, p1, q1 = 0, 1, 1, 0
    limit = mp.mpf(10) ** (digits_trusted // 2)
    while True:
        a = int(mp.floor(y))
        p0, q0, p1, q1 = p1, q1, a * p1 + p0, a * q1 + q0
        terms.append(a)
        if q1 > limit:
            break
        y = 1 / (y - a)
    return terms, q1


terms, qmax = cf_test(t0 * t0)
print(f"continued fraction of t^2: {len(terms)} terms before the denominator passes 10^140; largest term {max(terms)}")
print("  => t^2 is not a fraction with denominator below 10^%d" % (len(str(qmax)) - 1 - len(str(max(terms)))))
terms_t, qmax_t = cf_test(t0)
print(f"continued fraction of t itself: {len(terms_t)} terms; largest term {max(terms_t)}")

print("\n" + "=" * 100)
print("5. WHY MATCHING MEASURED CONSTANTS PROVES NOTHING")
print("=" * 100)
mp.mp.dps = 60


def match(target, tol, label):
    """Find whole numbers p, q so that the circle of radius q and the line x = p give `target` within tol."""
    lo, hi = mp.mpf(-1) + mp.mpf(10) ** (-40), mp.mpf(0)   # the ratio falls from huge to pi/2 on this range
    for _ in range(400):
        mid = (lo + hi) / 2
        if mp.acos(mid) / mp.sqrt(1 - mid * mid) > target:
            lo = mid
        else:
            hi = mid
    t = (lo + hi) / 2
    y, p0, q0, p1, q1 = t, 0, 1, 1, 0
    while True:
        a = int(mp.floor(y))
        p0, q0, p1, q1 = p1, q1, a * p1 + p0, a * q1 + q0
        val = mp.acos(mp.mpf(p1) / q1) / mp.sqrt(1 - (mp.mpf(p1) / q1) ** 2) if abs(p1) < q1 else None
        if val is not None and abs(val - target) < tol:
            print(f"  {label}: target {mp.nstr(target, 15)} -> circle centre (0,0) radius {q1}, line x = {p1}"
                  f"  gives {mp.nstr(val, 15)}")
            return
        y = 1 / (y - a)


match(mp.mpf("137.035999177"), mp.mpf("2.1e-8"), "inverse fine-structure constant (CODATA 2022)")
match(mp.mpf("1836.152673426"), mp.mpf("3.2e-8"), "proton/electron mass ratio (CODATA 2022)")
match(mp.mpf("2026.1202"), mp.mpf("1e-8"), "a meaningless number (a date written as a decimal)")
match(mp.e, mp.mpf("1e-12"), "e to 12 digits (an approximation, not an exact hit)")

print()
print("A near miss worth knowing about: the half-angle that gives e is 126.0005 degrees.")
x = 7 * mp.pi / 10
print("  exactly 126 degrees gives", mp.nstr(x / mp.sin(x), 15), "= 7*pi/(5*golden ratio) =",
      mp.nstr(7 * mp.pi / (5 * (1 + mp.sqrt(5)) / 2), 15), "  versus e =", mp.nstr(mp.e, 15))
print("  and 126 degrees needs t^2 = (5 - sqrt5)/8 =", mp.nstr((5 - mp.sqrt(5)) / 8, 12), ", which is not a fraction.")
