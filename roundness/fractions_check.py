"""Checks the table (a) to (f) in HIGHDIM.md, section 2, with exact fractions (no rounding anywhere). TABLE holds the values printed there.
A polynomial in t and d is a dict {(i, j): coefficient of t^i d^j}."""
from fractions import Fraction as Q
from itertools import product
from math import comb
H = Q(1, 2); S = Q(3, 10); M = Q(39, 20)
def P(**k): return {(0, 0): Q(k.get("c", 0)), (1, 0): Q(k.get("t", 0)), (0, 1): Q(k.get("d", 0))}
def add(*a):
    r = {}
    for p in a:
        for k, v in p.items(): r[k] = r.get(k, 0)+v
    return {k: v for k, v in r.items() if v}
def mul(*a):
    r = {(0, 0): Q(1)}
    for p in a:
        n = {}
        for (i, j), v in r.items():
            for (k, l), w in p.items(): n[i+k, j+l] = n.get((i+k, j+l), 0)+v*w
        r = n
    return {k: v for k, v in r.items() if v}
def sc(p, k): return {i: v*k for i, v in p.items()}
def dt(p): return {(i-1, j): i*v for (i, j), v in p.items() if i}
def integ(p, lo, hi):                                     # integral over t: list of coefficients in d
    r = {}
    for (i, j), v in p.items(): r[j] = r.get(j, 0)+v*(hi**(i+1)-lo**(i+1))/(i+1)
    return [r.get(j, Q(0)) for j in range(max(r, default=0)+1)]
def plus(a, b): return [(a[i] if i < len(a) else 0)+(b[i] if i < len(b) else 0) for i in range(max(len(a), len(b)))]
def nonneg(p, lo, hi, depth=0):
    """Proof that p(t, d) >= 0 for lo <= t <= hi, 0 <= d <= 1: all Bernstein coefficients >= 0, else cut the t-range in half."""
    n, m = max(i for i, _ in p), max(j for _, j in p); x = {(0, 0): lo, (1, 0): hi-lo}; pw = [{(0, 0): Q(1)}]
    for _ in range(n): pw.append(mul(pw[-1], x))
    q = add(*[{(a, j): v*w for (a, _), w in pw[i].items()} for (i, j), v in p.items()])
    if all(sum(q.get((a, b), 0)*Q(comb(i, a), comb(n, a))*Q(comb(j, b), comb(m, b)) for a in range(i+1) for b in range(j+1)) >= 0 for i, j in product(range(n+1), range(m+1))): return True
    return depth < 12 and nonneg(p, lo, (lo+hi)/2, depth+1) and nonneg(p, (lo+hi)/2, hi, depth+1)
one, t, d, u = P(c=1), P(t=1), P(d=1), P(c=1, t=-1)
phi = [sc(mul(t, t), 2), add(one, sc(mul(u, u), -2))]; ends = [(Q(0), H), (H, Q(1))]
def bump(x): return add(one, mul(d, x, add(P(c=H, d=H), sc(mul(d, x), -Q(1, 3)))))
f = [mul(add(one, sc(x, -1)), bump(x)) for x in phi]; g = [mul(x, bump(add(one, sc(x, -1)))) for x in phi]; psi = [add(one, sc(mul(add(one, sc(x, -1)), add(one, sc(x, -1))), -1)) for x in phi]
b = sc(P(c=-S, t=1), 1/(1-S)); r = mul(b, b); a = add(sc(u, Q(11, 6)), sc(mul(u, u, u), -H)); late = [(S, H), (H, Q(1))]
def both(F, G, where): return plus(*[integ(mul(dt(F[i]), dt(G[i])), *where[i]) for i in (0, 1)])
bad = 0
q = lambda *a: [Q(x) for x in a]
TABLE = dict(rr=Q(40, 21), pp=Q(172, 105), ff=q("4/3", 0, "46/315", "32/315", "1649/41580"), c=q(0, "4/3", "16/105", "62/315", "-32/945", "-389/13860"), d=q("218/245", "37729/183750", "1237382/9646875"), kk=Q(39148781, 54000000))
trim = lambda c: c[:max((j for j, v in enumerate(c) if v), default=-1)+1]
def say(ok, text): global bad; bad += not ok; print("ok   " if ok else "WRONG", text)
show = lambda c: " + ".join(f"({v}) d^{j}" if j else str(v) for j, v in enumerate(c) if v) or "0"
Ir = integ(mul(dt(r), dt(r)), S, Q(1))[0]; say(Ir == Q(40, 21) and Ir < M, f"int r'^2 = {Ir} = {float(Ir):.5f}")
Ip = both(psi, psi, ends)[0]; say(Ip < M, f"int psi'^2 = {Ip} = {float(Ip):.5f}")
F = both(f, f, ends); G = both(g, g, ends); C = both(f, g, ends); say(F == G, "int f'^2 = int g'^2 = "+show(F)); print("      int f'g' =", show(C))
val = lambda c, x: sum(v*x**j for j, v in enumerate(c)); poly = lambda c: {(0, j): v for j, v in enumerate(c) if v}
say(nonneg(add({(0, 0): M, (1, 0): Q(0)}, sc(poly(F), -1)), Q(0), Q(1)), f"int f'^2 <= {M} for 0 <= d <= 1 (at d = 1: {float(val(F, 1)):.5f})")
w = add(poly(F), poly(C), sc(mul(d, poly(C)), -1)); say((0, 0) not in w and nonneg(add(sc(d, M), sc(w, -1)), Q(0), Q(1)), "int f'^2 + (1-d) int f'g' <= (39/20) d;  left side = "+show([w.get((0, j), Q(0)) for j in range(9)]))
J = sc(poly(plus(integ(mul(dt(f[0]), dt(r)), S, H), integ(mul(dt(f[1]), dt(r)), H, Q(1)))), -1); L = integ(mul(dt(mul(a, b)), dt(mul(a, b))), S, Q(1))[0]
say(nonneg(add({(0, 0): M-L}, sc(J, -1)), Q(0), Q(1)), f"-int f'r' + int ((ab)')^2 <= 39/20;  first = {show([J.get((0, j), Q(0)) for j in range(3)])}, second = {L}; at d = 1 the sum is {float(val([J.get((0, j), Q(0)) for j in range(3)], 1)+L):.5f}")
for i in (0, 1):
    say(nonneg(add(mul(a, a), sc(f[i], -1)), *late[i]), f"a^2 >= f on part {i+1} of [3/10, 1]"); say(nonneg(add(f[i], sc(add(one, sc(phi[i], -1)), -1)), *ends[i]), f"f >= 1 - phi on part {i+1}")
    s = add(f[i], g[i]); say(nonneg(add(mul(s, s), sc(mul(d, f[i], g[i]), -2), sc(one, -1)), *ends[i]), f"f^2 + g^2 + 2(1-d) f g >= 1 on part {i+1}")
    say(nonneg(g[i], *ends[i]), f"g >= 0 on part {i+1}")
# the by-hand expansion in (f): with m = phi(1-phi), left side - 1 = 2 d^2 m {(1-d)/6 + m [bracket]} and bracket >= 1/36
def bracket(m): e = P(c=1, d=Q(2, 3)); q = P(c=1, d=1); return add(sc(mul(e, e), H), sc(d, -Q(2, 3)), sc(mul(d, add(sc(mul(q, q), Q(1, 4)), sc(mul(d, q), -Q(1, 6)), sc(mul(d, d, m), Q(1, 9)))), -1))
for i in (0, 1):
    m = mul(phi[i], add(one, sc(phi[i], -1))); s = add(f[i], g[i]); say(not add(mul(s, s), sc(mul(d, f[i], g[i]), -2), sc(one, -1), sc(mul(d, d, m, add(P(c=Q(1, 6), d=-Q(1, 6)), mul(m, bracket(m)))), -2)), f"the expansion used in the proof of (f), part {i+1}")
say(nonneg(add(bracket(t), sc(one, -Q(1, 36))), Q(0), Q(1, 4)), "square bracket >= 1/36 for 0 <= m <= 1/4")
say(TABLE["rr"] == Ir and TABLE["pp"] == Ip and TABLE["ff"] == trim(F) and TABLE["c"] == trim([w.get((0, j), Q(0)) for j in range(9)]) and TABLE["d"] == trim([J.get((0, j), Q(0)) for j in range(9)]) and TABLE["kk"] == L, "the values printed in the table are these values")
say(val(F, 1) <= Q("1.6207") and val(TABLE["d"], 1)+L <= Q("1.9484"), "the rounded bounds 1.6207 and 1.9484 in the table")
print("PROBLEMS" if bad else "the table in section 2 is right"); raise SystemExit(bad > 0)
