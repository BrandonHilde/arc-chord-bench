import re, sys, json
from fractions import Fraction as F
lean, refined = sys.argv[1], sys.argv[2]
t = open(lean).read()
P = [int(v) for v in re.search(r"def P : List ℤ := \[(.*?)\]", t, re.S).group(1).split(",")]
lo = F(*map(int, re.search(r"def lo : ℚ := (\d+) / (\d+)", t).groups()))
hi = F(*map(int, re.search(r"def hi : ℚ := (\d+) / (\d+)", t).groups()))
r = json.load(open(refined))
Rlo, Rhi = F(r["radius_lower"]), F(r["radius_upper"])
xlo, xhi = (Rlo - 1) ** 2, (Rhi - 1) ** 2
ev = lambda x: sum(c * x ** i for i, c in enumerate(P))
print("degree of our polynomial in x=(R-1)^2:", len(P) - 1)
print("their bracket for (R-1)^2 lies inside our Lean interval:", lo < xlo and xhi < hi)
a, b = ev(xlo), ev(xhi)
print("our polynomial changes sign across their bracket:", a * b < 0, "(signs", (a > 0) - (a < 0), (b > 0) - (b < 0), ")")
print("width of their bracket in x:", float(xhi - xlo))
# is the sign change unique in our Lean interval? count sign changes on a fine grid as a sanity check
n = 2000; pts = [lo + (hi - lo) * i / n for i in range(n + 1)]
s = [ev(p) > 0 for p in pts]
print("sign changes of our polynomial across our Lean interval (grid of 2000):", sum(s[i] != s[i + 1] for i in range(n)), " interval width", float(hi - lo))
