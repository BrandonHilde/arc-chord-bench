# Arc and Chord Bench

A small workbench for one question: when a straight line crosses a circle, how does the
distance between the two crossing points along the circle (the arc) compare with the
straight distance between them (the chord)?

The simplest case is a line through the centre. The arc is half the circle and the chord
is a diameter, so the ratio is π/2. Moving the line or the circle changes the ratio, and
this repository is a set of tools for exploring what values come out.

## Try the tool

Open `tool/index.html` in a browser, or use the hosted copy at
<https://www.brandonhilde.com/arc-chord-bench/tool/>.

- Add circles, drag them, resize them, and tilt or shift the line.
- Every crossing point is lettered, and a table shows the arc-to-chord ratio for each
  circle, the short way round and the long way round.
- Pick a target number. The tool marks the closest ratio and says how far off it is.
- "Close the gap" moves one shape a little, measures again, and uses the change to
  predict where the gap reaches zero. It repeats until the target is hit and shows each
  step. This is the secant method.
- "Path between two points" finds the shortest route that stays on the circles, changing
  circle only where two circles cross, and compares it with the straight distance.
- "Exact relations" lists any exact identities between the circles in the drawing. Two
  built-in examples show them: two arcs that make a semicircle, and three arcs that make
  a full circle.

The tool works to about 15 significant digits. The Python scripts go much further.

## What the ratio is

Let t be the distance from the circle's centre to the line, divided by the radius. Then

- short way: `arccos(t) / sqrt(1 - t^2)`
- long way: `arccos(-t) / sqrt(1 - t^2)`

So the ratio depends on t alone. The short way runs from π/2 (line through the centre)
down toward 1 (line nearly touching). The long way runs from π/2 upward without limit.

## What the scripts found

The scripts use whole-number rules: circles have whole-number centres and radii, and the
line passes through two whole-number points.

1. **Not every t is possible.** t² is always a fraction, and only fractions whose
   squarefree part is built from 2 and primes of the form 4k+1 occur. The 30° case
   (t² = 3/4) cannot be drawn with whole numbers.
2. **Every ratio is transcendental.** This follows from the Lindemann–Weierstrass
   theorem. No configuration gives exactly 2, 3/2, √2 or the golden ratio.
3. **π appears in exactly three configurations**: t² = 0, 1/4 and 1/2, giving π/2,
   2π/(3√3), 4π/(3√3), π/(2√2) and 3π/(2√2).
4. **The angles obey exact addition rules.** For example
   `arccos(33/65) = π − arccos(3/5) − arccos(5/13)`, which is the whole-number fact
   `(3+4i)(5+12i) = −33+56i`. There is one basic angle for each prime of the form 4k+1.
5. **The number e is not produced** by any configuration whose whole numbers have fewer
   than about 200 digits. The value of t² it would need is not a fraction with a
   denominator under about 890 digits. A proof that it never happens appears to be out of
   reach of known mathematics. There is a near miss: a half-angle of exactly 126° gives
   7π/(5φ) = 2.718255…, against e = 2.718281…, but that angle is not allowed by the rules.
6. **Matching a measured constant proves nothing.** Any number can be matched as closely
   as you like by choosing large enough whole numbers. The script matches the inverse
   fine-structure constant, the proton-to-electron mass ratio, and a date written as a
   decimal, all equally well. What would be remarkable is a target hit by small or simple
   coordinates, and the tool reports the coordinate for that reason.

## Exact relations between circles

`relations.py` looks for identities between the half-angles φ = arccos(t) of different
circles, and proves each one with whole-number arithmetic (no decimals).

Every circle with whole-number radius r and whole-number distance d from the line belongs
to a family, named by a squarefree number m: r² − d² = m·s². The half-chord is s·√m.

- Among the 5,153 fractions d/r with r ≤ 130 there are 2,300 families.
- Circles combine only within a family. Among 1,100 circles with r ≤ 60, no pair from two
  different families combines (this part is a numerical check, not a proof).
- Within a family the script found 100 exact two-circle relations and 595 exact
  three-circle relations. They are the doubling and addition rules for angles, for example
  `2 φ(3/4) = φ(1/8)` in family 7 and `φ(3/5) + φ(5/13) + φ(33/65) = π` in family 1.
- Family 1 (whole-number half-chords, the Pythagorean triples) also has complementary
  pairs such as `φ(3/5) + φ(4/5) = π/2`.

Stated as arcs: two circles of radius 5 with centres 3 and 4 from the line have short arcs
that together make exactly one semicircle of radius 5. Three circles of radius 65 with
centres 39, 25 and 33 from the line have short arcs that together make exactly one full
circle of radius 65.

## The same method on a packing problem

`packing.py` applies the nudge-and-extrapolate method to a long-standing problem: fitting
n equal circles of radius 1 into the smallest possible circle. The best arrangements for
n = 15, 16, 17 and 18 were found between 1969 and 1975. For fifty years nobody could prove
they were the best possible. A computer-assisted proof for n = 15, 16, 17, 18 and 20 was
posted online in October 2026
([paper and verification programs](https://nor-git.pages.dev/circle-packing/)); as far as
we know it has not yet been formally reviewed.

The script starts from random arrangements, nudges the circles until no small move shrinks
the outer circle, sharpens the best arrangement to thousands of digits using the pairs of
circles that touch, and then looks for an exact polynomial that the radius satisfies.

| n | Outer radius found | Matches the published value | Exact description found |
|---|---|---|---|
| 15 | 4.521356964706164… | yes, to 60 digits | root of a degree-8 polynomial; equals `1 + sqrt(6 + 2/sqrt(5) + 4*sqrt(1 + 2/sqrt(5)))` |
| 16 | 4.615425594873194… | yes (4.615…) | root of a degree-180 polynomial, stored in `packing16_polynomial.json` |
| 17 | 4.792033748310579… | yes (4.792…) | root of a degree-26 polynomial, given below |
| 18 | 4.863703305156273… | yes (4.863…) | `R^4 − 4R^3 − 10R^2 + 28R + 1 = 0`, that is `1 + sqrt(2) + sqrt(6)` |

For n = 15, 29 of 400 random starts reached the best-known arrangement, the rest settled
into worse ones, and none did better.

### The radius for 17 circles as one polynomial

Write `x = (R − 1)^2`, where R is the outer radius for 17 circles. Then x is a root of

```
75 x^13 − 4036 x^12 + 96896 x^11 − 1388224 x^10 + 13169152 x^9 − 86003712 x^8
+ 391176192 x^7 − 1241759744 x^6 + 2749235200 x^5 − 4215275520 x^4
+ 4383047680 x^3 − 2948595712 x^2 + 1157627904 x − 201326592 = 0
```

with `x = 14.37951994…`. This polynomial cannot be factored, so 13 is the true degree of x
and 26 is the true degree of R.

How sure is this? Run at 3,000 digits (`packing.py 17 400 30 3000`), the polynomial was
found from the first 2,250 digits of the radius and then checked against 750 further digits
it had never seen; it is zero on all of them. That
is overwhelming numerical evidence, but it is not a proof: a proof would derive the
polynomial from the touching conditions by algebra. We have not found this polynomial
written out anywhere else. The October 2026 paper describes the same radius by a chain of
square-root formulas instead.

### The radius for 16 circles as one polynomial

For 16 circles the exact description is much larger. With `x = (R − 1)^2 = 13.07130223…`,
x is a root of a polynomial of degree 90 whose whole-number coefficients run to 69 digits.
It cannot be factored, so R itself has degree 180. The coefficients are in
`packing16_polynomial.json`.

It was found from the first 9,000 digits of the radius and is still zero on 3,000 further
digits. `check16.py` recomputes the radius from scratch and puts it into the polynomial.
The same caution applies as for 17 circles: this is numerical evidence, not a derivation,
and we have not found the polynomial written out anywhere else.

The default search in `packing.py` stops at degree 30, so it reports no polynomial for
n = 16. Smaller searches miss this one because of its size.

### What this does and does not show

The method finds the best-known arrangements from scratch and recovers exact descriptions
of them, and it gives evidence that nothing better is nearby. It cannot prove that nothing
better exists. That is a different kind of work, and it is what the October 2026 paper
claims to have done.

## What is and is not new here

Items 1 to 4 and the exact relations are classical results (Lindemann–Weierstrass,
Niven's theorem, the angle-addition formulas, and the arithmetic of Gaussian integers)
applied to this picture. Nothing here is a new theorem.
The repository is offered as a way to see those results in one concrete drawing and to
test ideas about it quickly and honestly.

## Run the scripts

```
python3 -m venv .venv
.venv/bin/pip install -r requirements.txt
.venv/bin/python explore.py    # the six findings above, at 60 to 320 digits
.venv/bin/python recheck.py    # the delicate checks again at 2,000 digits, plus exact proofs
.venv/bin/python figure.py     # ratios for one sample drawing; writes shape.svg
.venv/bin/python relations.py  # exact relations between circles, proved with integers
.venv/bin/python packing.py 15 # the method applied to packing 15 circles in a circle
.venv/bin/python packing.py 17 # the same for 17 circles; prints the degree-26 polynomial
.venv/bin/python check16.py    # rechecks the stored polynomial for 16 circles
```

## Limits

- The tool's relation finder works to 11 digits. Use `relations.py` for exact proofs.
- The path finder gives the shortest route along the circles. Other routes between the
  same two points are not listed.
- "Not a fraction with a small denominator" is numerical evidence, not a proof.

## License

Apache License 2.0. See `LICENSE` and `NOTICE`. You are free to use and adapt this work.
If you pass it on, keep the copyright and `NOTICE` file with it and say what you changed.
