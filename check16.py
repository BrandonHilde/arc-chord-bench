"""Check the exact polynomial for 16 circles against the radius, recomputed from scratch.

packing16_polynomial.json holds a polynomial of degree 90 in x = (R - 1)^2, where R is the outer
radius of the best-known packing of 16 unit circles. This script finds that packing again with
packing.py, sharpens the radius to the number of digits asked for, and puts it into the polynomial.

Usage:  python check16.py [digits]      (default 2000; the polynomial was found at 12,000)
"""
import json
import sys

digits = int(sys.argv[1]) if len(sys.argv) > 1 else 2000
sys.argv = ["packing.py", "16", "400", "0"]          # steps 1 to 3 only
scope = {"__name__": "packing"}
exec(compile(open("packing.py").read(), "packing.py", "exec"), scope)
mp = scope["mp"]
u, left = scope["sharpen"](scope["u"], digits)
mp.mp.dps = digits + 200
x = (u[0] - 1) ** 2
co = [int(c) for c in json.load(open("packing16_polynomial.json"))["coefficients_constant_term_first"]]
terms = [c * x ** k for k, c in enumerate(co)]
total, largest = abs(sum(terms)), max(abs(t) for t in terms)
print(f"\ndegree of the polynomial in x = (R - 1)^2: {len(co) - 1}")
print("x =", mp.nstr(x, 40))
print("largest single term :", mp.nstr(largest, 5))
print("sum of all the terms:", mp.nstr(total, 5))
print(f"the terms cancel to {int(mp.log10(largest / total))} digits (asked for {digits})")
