# Independent count (Burnside's lemma) of arrangements of m outer circles into k gaps, up to rotation and reflection.
from math import comb, gcd
def fixed_rot(m, k, s):            # compositions fixed by rotation by s: g = gcd(k,s) free gaps, each repeated k/g times
    g = gcd(k, s); rep = k // g
    return comb(m // rep + g - 1, g - 1) if m % rep == 0 else 0
def weak(total, parts): return comb(total + parts - 1, parts - 1) if parts > 0 else (1 if total == 0 else 0)
def fixed_refl(m, k):              # all k reflections of a k-cycle of gaps
    tot = 0
    if k % 2:                      # each axis fixes one gap, pairs the rest
        f = sum(weak((m - a) // 2, (k - 1) // 2) for a in range(m + 1) if (m - a) % 2 == 0); tot = k * f
    else:
        f2 = sum(weak((m - a - b) // 2, (k - 2) // 2) for a in range(m + 1) for b in range(m - a + 1) if (m - a - b) % 2 == 0)
        f0 = weak(m // 2, k // 2) if m % 2 == 0 else 0
        tot = (k // 2) * (f2 + f0)
    return tot
total = 0
for m in range(8, 14):
    k = 21 - m
    n = (sum(fixed_rot(m, k, s) for s in range(k)) + fixed_refl(m, k)) // (2 * k); total += n
    print(f"{m} outer + {k} inner: {n} classes")
print("total", total)
