"""A single recursive lower bound for every n, built from three general facts:
  (1) wall circles need angle alpha = 2 asin(1/b) each;
  (2) every other circle can be assumed to have its centre within q = b - 4/b of the middle;
  (3) an inner circle at distance r > b - 2 from the middle blocks an arc of half-width h(r) of the wall, and
        m*alpha + sum max(0, 2h(r_i) - alpha) <= 2 pi          (angular budget)
  plus two facts about the inner radii: the j-th smallest is at least R(j) - 1, and the two smallest add to >= 2.
For each n this gives the smallest b at which the inequalities can hold.  Compare with the true b."""
import json, math
rows = {t["n"]: t["R"] for t in json.load(open("unified/table.json"))}; rows[1] = 1.0
def feasible(n, b):
    if b < 1: return False
    alpha = 2 * math.asin(1 / b); M = int(math.pi / math.asin(1 / b) + 1e-12); q = b - 4 / b
    def cost(r):
        if r <= max(b - 2, 0) or r <= 0: return 0.0
        c = (b * b + r * r - 4) / (2 * b * r)
        return max(0.0, 2 * math.acos(max(-1, min(1, c))) - alpha)
    for m in range(min(M, n), -1, -1):
        k = n - m
        if k == 0: return True
        if k >= 1 and q < rows[k] - 1 - 1e-12: continue           # the inner circles must fit within q
        if k == 1: tot = 0.0
        else:
            hi = min(2.0, q)
            if hi < 1: continue
            tot = min(cost(2 - t) + cost(t) for t in [1 + (hi - 1) * s / 400 for s in range(401)])
            tot += sum(cost(rows[j] - 1) for j in range(3, k + 1))
        if m * alpha + tot <= 2 * math.pi + 1e-12: return True
    return False
print(" n   true b    this bound  (of true)   classical area bound  (of true)")
out = []
for n in range(2, 31):
    lo = 1.0; step = 0.0005; b = lo
    while not feasible(n, b): b += step
    lo, hi = b - step, b
    for _ in range(40):
        mid = (lo + hi) / 2
        if feasible(n, mid): hi = mid
        else: lo = mid
    tb = rows[n] - 1
    A = math.pi / (2 * math.sqrt(3)); B = math.pi / 2; ol = (-B + math.sqrt(B * B + 4 * A * (n - 1))) / (2 * A)   # Oler: n <= 1 + pi b/2 + pi b^2/(2 sqrt 3)
    out.append(dict(n=n, true_b=tb, bound=hi, oler=ol))
    print(f"{n:2d}  {tb:.5f}   {hi:.5f}   {100 * hi / tb:6.2f}%      {ol:.5f}          {100 * ol / tb:6.2f}%   {'exact' if abs(hi - tb) < 1e-6 else ''}")
json.dump(out, open("unified/budget_bound.json", "w"), indent=1)
