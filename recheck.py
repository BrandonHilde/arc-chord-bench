"""Re-run the delicate checks at 2,000 digits, and prove the angle relations exactly (no decimals at all)."""
import mpmath as mp

mp.mp.dps = 2000
tiny = mp.mpf(10) ** (-1900)

print("precision now: 2000 decimal digits (pi itself is computed to that many digits)\n")

# --- 1. the near miss with e ------------------------------------------------------------------
x0 = mp.findroot(lambda x: x - mp.e * mp.sin(x), mp.mpf("2.2"))
print("half-angle that gives exactly e:", mp.nstr(mp.degrees(x0), 40), "degrees")
x126 = 7 * mp.pi / 10
r126 = x126 / mp.sin(x126)
print("ratio at exactly 126 degrees   :", mp.nstr(r126, 40))
print("e                              :", mp.nstr(mp.e, 40))
print("difference e - ratio(126 deg)  :", mp.nstr(mp.e - r126, 30), " (not zero: a genuine miss)")
print("identity check, ratio(126 deg) - 7*pi/(5*phi) =", mp.nstr(r126 - 7 * mp.pi / (5 * (1 + mp.sqrt(5)) / 2), 5))

# --- 2. is t^2 for e a fraction? ---------------------------------------------------------------
t2 = mp.cos(x0) ** 2
y, p0, q0, p1, q1, terms = t2, 0, 1, 1, 0, []
limit = mp.mpf(10) ** 900
while q1 < limit:
    a = int(mp.floor(y))
    p0, q0, p1, q1 = p1, q1, a * p1 + p0, a * q1 + q0
    terms.append(a)
    y = 1 / (y - a)
print(f"\ncontinued fraction of t^2 for e: {len(terms)} terms until the denominator passes 10^900;"
      f" largest term {max(terms)}")
print("  a fraction would end the expansion (seen as one astronomically large term); none appears,")
print("  so t^2 is not a fraction with a denominator of fewer than about 890 digits")

# --- 3. the three pi cases, at full precision -------------------------------------------------
print("\nhalf-angle / pi for the three special cases (should be exactly 1/2, 1/3, 1/4):")
for name, t in (("t^2 = 0", mp.mpf(0)), ("t^2 = 1/4", mp.mpf(1) / 2), ("t^2 = 1/2", mp.sqrt(mp.mpf(1) / 2))):
    v = mp.acos(t) / mp.pi
    target = {"t^2 = 0": mp.mpf(1) / 2, "t^2 = 1/4": mp.mpf(1) / 3, "t^2 = 1/2": mp.mpf(1) / 4}[name]
    print(f"  {name}: error {mp.nstr(abs(v - target), 5)}")
print("and a nearby non-special case for contrast, t^2 = 1/5: half-angle/pi =",
      mp.nstr(mp.acos(mp.sqrt(mp.mpf(1) / 5)) / mp.pi, 30))

# --- 4. the angle relations, proved with whole numbers only -----------------------------------
# acos(p/h) is the direction of the point (p, q) with p^2 + q^2 = h^2. Multiplying two such
# points as complex numbers adds their directions. So each relation is one whole-number product.
print("\nexact whole-number proofs of the angle relations (complex multiplication, no rounding):")


def mul(u, v):
    return (u[0] * v[0] - u[1] * v[1], u[0] * v[1] + u[1] * v[0])


def conj(u):
    return (u[0], -u[1])


a5, a13, a17 = (3, 4), (5, 12), (8, 15)
print("  (3+4i)(5+12i)        =", mul(a5, a13), " -> direction pi - acos(33/65), so acos(33/65) = pi - acos(3/5) - acos(5/13)")
print("  (5+12i)(3-4i)        =", mul(a13, conj(a5)), "  -> direction acos(63/65),      so acos(63/65) = acos(5/13) - acos(3/5)")
print("  (3+4i)^2             =", mul(a5, a5), "  -> direction pi - acos(7/25),  so acos(7/25) = pi - 2 acos(3/5)")
w = mul(a5, conj(a17))
print("  (3+4i)(8-15i)        =", w, " with 84^2 + 13^2 =", 84 * 84 + 13 * 13, "= 85^2 =", 85 * 85)
print("     its direction is acos(3/5) - acos(8/17), and also acos(13/85) - pi/2,")
print("     so pi + 2 acos(3/5) - 2 acos(8/17) - 2 acos(13/85) = 0. Numerical confirmation:")
mp.mp.dps = 50
lhs = mp.pi + 2 * mp.acos(mp.mpf(3) / 5) - 2 * mp.acos(mp.mpf(8) / 17) - 2 * mp.acos(mp.mpf(13) / 85)
print("     pi + 2 acos(3/5) - 2 acos(8/17) - 2 acos(13/85) =", mp.nstr(lhs, 5))
