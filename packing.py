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

Usage:  python packing.py [n] [random starts] [largest polynomial degree to try] [digits] [seed]
        defaults: 15 circles, 300 starts, degree 32, 1500 digits, seed 2026
"""
import sys

import mpmath as mp

import packlib

n = int(sys.argv[1]) if len(sys.argv) > 1 else 15
starts = int(sys.argv[2]) if len(sys.argv) > 2 else 300
max_degree = int(sys.argv[3]) if len(sys.argv) > 3 else 32
digits = int(sys.argv[4]) if len(sys.argv) > 4 else 1500
seed = int(sys.argv[5]) if len(sys.argv) > 5 else 2026

state = packlib.search(n, starts, seed)
print(f"n = {n}: {starts} random starts, {state['settled']} settled into a valid packing")
print("distinct outer radii reached (radius: how many starts ended there), smallest first:")
for r, c in state["levels"][:8]:
    print(f"   {r:.10f}: {c}")
if len(state["levels"]) > 8:
    print(f"   ... and {len(state['levels']) - 8} larger ones")

packlib.contacts(state)
fixed, unknowns, eq_wall, eq_touch = packlib.system(state)
print(f"\nbest arrangement: {len(state['wall'])} circles touch the outer circle, {len(state['touch'])} pairs touch"
      f" each other, {len(state['loose'])} circle(s) can still rattle")
print(f"contact equations: {len(eq_wall) + len(eq_touch)}, unknowns: {len(unknowns)}")

R, centres, left = packlib.sharpen(state, 50)
print("largest leftover in the contact equations:", mp.nstr(left, 5))
print(f"\nouter radius from the optimiser : {state['R']:.12f}")
print("outer radius sharpened          :", mp.nstr(R, 45))
if n == 15:
    pirl = 1 + mp.sqrt(6 + 2 / mp.sqrt(5) + 4 * mp.sqrt(1 + 2 / mp.sqrt(5)))
    print("Pirl's 1969 value, exact formula:", mp.nstr(pirl, 45))
    print("   formula: 1 + sqrt(6 + 2/sqrt(5) + 4*sqrt(1 + 2/sqrt(5)))")
    print("difference                      :", mp.nstr(R - pirl, 5))

# ---- step 4: is the sharpened radius an exact algebraic number? ----
# The touching conditions only involve (R - 1)^2, so the search is for a whole-number polynomial in
# x = (R - 1)^2. That halves the degree. The result is then rewritten in terms of R.
if max_degree > 0:
    R, centres, left = packlib.sharpen(state, digits)
    mp.mp.dps = digits + 30
    x = (R - 1) ** 2
    half = max(1, max_degree // 2)
    degrees = sorted({min(half, d) for d in (4, 8, 16, 32, 64, 128, half)})
    found = packlib.find_polynomial(x, digits, degrees)
    if found:
        co, cancel = found
        print(f"\nexact description: x = (R - 1)^2 is a root of a polynomial of degree {len(co) - 1}:")
        print("   " + packlib.show(co, "x"))
        for f in packlib.in_terms_of_radius(co):
            if abs(mp.polyval(f[::-1], R)) < mp.mpf(10) ** (-digits // 2):
                print(f"in terms of R, degree {len(f) - 1}:")
                print("   " + packlib.show(f, "R"))
        print(f"   found from the first {digits * 3 // 4} digits; the terms cancel to {int(cancel)} digits")
    else:
        print(f"\nno polynomial of degree up to {2 * half} in R fits the radius at {digits} digits")
