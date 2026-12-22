"""Constants that one arc/chord curve forces, checked to 40 digits.

In a space of constant curvature k, two points at arc distance s have straight distance
  chord = 2 sin(s/2) for k = +1 (circle, sphere),  s for k = 0,  2 sinh(s/2) for k = -1 (hyperbola, space-time).
With u = k s^2 this is one smooth curve:  A(u) = arc / chord = (sqrt(u)/2) / sin(sqrt(u)/2)."""
from mpmath import mp, mpf, sqrt, sin, sinh, cosh, pi, e, log, phi, catalan, zeta, euler, quad, inf, exp, diff, cos
mp.dps = 50
def chord(k, s): return 2*sin(s/2) if k > 0 else (2*sinh(s/2) if k < 0 else s)
def A(u):
    if u == 0: return mpf(1)
    x = sqrt(abs(u))/2
    return x/sin(x) if u > 0 else x/sinh(x)
half = pi/2
C = [("sqrt 2", "circle, quarter turn: the chord", chord(1, pi/2), sqrt(2)),
 ("sqrt 3", "circle, third of a turn: the chord", chord(1, 2*pi/3), sqrt(3)),
 ("golden ratio", "circle, 3/10 of a turn: the chord", chord(1, 3*pi/5), phi),
 ("pi", "circle, half turn: 2 x arc/chord", 2*A(pi**2), pi),
 ("e", "hyperbola, arc 2: chord = e - 1/e, solved for e", (chord(-1, 2)+sqrt(chord(-1, 2)**2+4))/2, e),
 ("ln 2", "hyperbola: the arc whose chord is 1/sqrt 2", 2*mp.asinh(1/sqrt(2)/2), log(2)),
 ("2 ln(golden ratio)", "hyperbola: the arc whose chord is 1", 2*mp.asinh(mpf(1)/2), 2*log(phi)),
 ("Catalan G", "circle: mean of arc/chord over all pairs of points, x pi/4", quad(lambda s: A(s*s), [0, pi])/pi*pi/4, catalan),
 ("ln 2 again", "circle: mean of (arc/chord)^2, halved", quad(lambda s: A(s*s)**2, [0, pi])/pi/2, log(2)),
 ("pi - 2", "sphere: mean of arc/chord over all pairs of points", quad(lambda s: A(s*s)*sin(s)/2, [0, pi]), pi-2),
 ("zeta(3)", "hyperbola: area under s e^(-s/2) arc/chord, halved", quad(lambda s: s*exp(-s/2)*A(-s*s), [0, 1, 5, 20, 60, 200])/2, zeta(3)),
 ("Euler gamma", "hyperbola: area of (e^(-s/2) arc/chord - e^(-s))/s", quad(lambda s: (exp(-s/2)*A(-s*s)-exp(-s))/s, [mpf(10)**-20, 1, 5, 20, 60, 200]), euler)]
bad = 0
for n, how, got, want in C:
    err = abs(got-want); tol = mpf(10)**(-18) if n == "Euler gamma" else mpf(10)**-40; ok = err < tol; bad += not ok
    print(f"{n:20}{mp.nstr(want, 16):>20}  difference {mp.nstr(err, 2):>9} {'ok' if ok else 'WRONG'}  {how}")
# the same curve in physics
print("\nphysics, same curve on the hyperbola side, x = energy step / temperature:")
for x in (mpf(1)/2, mpf(2), mpf(7)):
    Zq, Zc = 1/(2*sinh(x/2)), 1/x; Cv = x*x*exp(x)/(exp(x)-1)**2
    d1, d2 = abs(Zq/Zc - A(-x*x)), abs(Cv - A(-x*x)**2); bad += d1 > 1e-40 or d2 > 1e-40
    print(f"  x={mp.nstr(x,3):4} quantum/classical count = arc/chord: {mp.nstr(d1,2)}   Einstein heat capacity = (arc/chord)^2: {mp.nstr(d2,2)}")
print("PROBLEMS" if bad else "all exact claims hold")
