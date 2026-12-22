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

## Curved surfaces: how small can the worst ratio be?

For any closed surface, take the largest arc ÷ chord over all pairs of its points. A round ball has π/2 = 1.571. How small can this worst
ratio be? S. Baader, L. Studer and R. Züst asked this in 2019 ([arXiv:1904.07824](https://arxiv.org/abs/1904.07824)). New results are in [`roundness/`](roundness/):

| | Known before | Here | Proof |
|---|---|---|---|
| No convex surface in ordinary space can be below | 1.111 | [**1.357**](roundness/LOWER.md) | Lean |
| No convex surface of any dimension can be below | 1.111 | [**1.262**](roundness/LOWER.md) | Lean |
| Best convex shape in ordinary space | 1.552 | [**below 1.52**](roundness/CONVEX.md) | by computer (C, not Lean) |
| Best shape in ordinary space, slight dents allowed | 1.552 | [**below 1.51**](roundness/PROOF.md) | by computer (C, not Lean) |
| Best shape in very high dimension (convex) | above √2 = 1.414 | [**below 1.4**](roundness/HIGHDIM.md) | Lean |
| The same, a better shape | | [**below 1.27**](roundness/ALMOST.md) | written, with a check by computer (C, not Lean) |

So over all dimensions, the smallest possible worst ratio of a convex surface is between 1.262 and 1.27. The last two rows also answer a question in that paper: can the worst ratio of a sphere, in some dimension, be √2 or smaller? Yes. "Known before" is the best we
found in the literature. We cannot be certain that nobody did this earlier, and no mathematician has reviewed it.

[`constants/`](constants/README.md) shows which well-known constants are exact arc and chord points, on one graph.

## The same method on a packing problem

The problem: fit n equal circles of radius 1 into the smallest possible outer circle.
The best arrangements known for most n were found by computer search and have never been
proved best. A computer-assisted proof for n = 15, 16, 17, 18 and 20 was posted online in
October 2026 ([paper and verification programs](https://nor-git.pages.dev/circle-packing/));
as far as we know it has not yet been formally reviewed. For n = 21 a candidate proof by
another author was posted on 3 December 2026; our independent re-check of it, which found no
error, is in [`optimality-21/`](optimality-21/README.md). The same author posted a candidate
proof for n = 22 the same day, fixing the radius to 50 digits; our re-check, which again found no
error, is in [`optimality-22/`](optimality-22/README.md). For n = 23 and above, nothing is proved.

A single rule that covers every n, a Lean proof that it is an exact test for every n, and Lean
proofs of the exact best radius for 2 to 9 circles are in [`unified/`](unified/README.md).

A limit for every n from 108 on is in [`turning/`](turning/README.md): a round wall turns and a honeycomb does not, so a packing in
a circle loses part of the edge bonus in the classical limit, close to 3.9% of it when n is large. This beats the classical limit
(Oler, 1961) for every n ≥ 108. The whole theorem is proved in Lean (`turning_bound`). It has not been reviewed by a mathematician.

The same idea works for points on a sphere (the Tammes problem): [`sphere/`](sphere/README.md) has a general limit that is stronger than the
one of Fejes Tóth (1943) from 839 points on, by an amount that grows with the number of points. The whole theorem is proved in Lean (`sphere_bound`).
It has not been reviewed by a mathematician.

The scripts here do three things for each n from 15 to 30:

1. **Find.** Start from random arrangements and nudge the circles until no small move
   shrinks the outer circle (`sweep.py`).
2. **Describe exactly.** Sharpen the best arrangement to thousands of digits using the
   pairs of circles that touch, then look for a whole-number polynomial that the outer
   radius R satisfies (`identify.py`).
3. **Prove the description.** Write every relationship between the circle centres exactly
   in terms of R, and check all the touching conditions with whole numbers and fractions
   only (`certify.py`, then `verify.py`).

### Results

Every radius below agrees with the published record
([Packomania](https://www.packomania.com/cci/cci.html), page dated 30 November 2026) to all
the digits published there. None is better than the record.

| n | Outer radius R | Starts that reached it | Loose circles | Exact polynomial for R | Proved exactly |
|---|---|---|---|---|---|
| 15 | 4.5213569647061642… | 29 of 400 | 0 | degree 8 | yes |
| 16 | 4.6154255948731939… | 298 of 400 | 0 | degree 180 (coefficients up to 69 digits) | yes |
| 17 | 4.7920337483105791… | 65 of 400 | 0 | degree 26 | yes |
| 18 | 4.8637033051562731… | 395 of 400 | 0 | degree 4 | yes |
| 19 | 4.8637033051562731… | 360 of 400 | 0 | degree 4 | yes |
| 20 | 5.1223207369915283… | 293 of 400 | 1 | degree 116 (coefficients up to 45 digits) | yes |
| 21 | 5.2523174750102422… | 344 of 400 | 2 | degree 94 (coefficients up to 36 digits) | yes |
| 22 | 5.4397189590722134… | 153 of 400 | 0 | none of degree up to 256 | — |
| 23 | 5.5452042225748582… | 78 of 400 | 0 | none of degree up to 256 | — |
| 24 | 5.6516610917654367… | 177 of 400 | 2 | none of degree up to 256 | — |
| 25 | 5.7528243308571153… | 15 of 400 | 1 | none of degree up to 256 | — |
| 26 | 5.8281765369429493… | 117 of 400 | 2 | none of degree up to 256 | — |
| 27 | 5.9063978473941545… | 148 of 400 | 0 | degree 122 (coefficients up to 51 digits) | yes |
| 28 | 6.0149380973715121… | 15 of 400 | 2 | none of degree up to 200 | — |
| 29 | 6.1385979039781456… | 47 of 400 | 4 | none of degree up to 200 | — |
| 30 | 6.1977410708792260… | 243 of 400 | 0 | degree 88 (coefficients up to 30 digits) | yes |

The arrangements are in `packings/`, with their polynomials. The proofs are in `proofs/`.
The polynomials for 15, 18 and 19 circles are the known formulas
`1 + sqrt(6 + 2/sqrt(5) + 4*sqrt(1 + 2/sqrt(5)))` and `1 + sqrt(2) + sqrt(6)`.
"None of degree up to 200" (or 256) means a search at 12,000 (or 16,000) digits found
nothing; the true polynomial may simply be larger.

### What "proved exactly" means

For each of those rows, `verify.py` checks a certificate using whole numbers, fractions and
intervals with guaranteed error bounds. No rounding is trusted. When it passes, this is
established:

> There is an arrangement of n unit circles, with exactly the listed pairs touching and no
> two overlapping, inside a circle of radius R, where `(R − 1)^2` is the one root of the
> stated polynomial in a stated tiny interval, and that polynomial cannot be factored.

So the radius of that arrangement is exactly the algebraic number described, not merely
equal to it for thousands of digits.

It does **not** establish that no better arrangement exists. For n = 27 and 30 that
question is open; for n = 21 see [`optimality-21/`](optimality-21/README.md). Nor does it check, beyond the published digits, that the arrangement is
the same one as in the published record or in the October 2026 paper; the radii agree to
every published digit and the numbers of contacts match.

How the proof works, briefly: any arrangement of points in a plane is captured by the
inner products between the points. The certificate gives each inner product as an exact
expression in `x = (R − 1)^2`. The verifier confirms, by exact algebra modulo the
polynomial, that these expressions really do come from points in a plane, that the wall
circles sit at distance exactly `R − 1` from the centre, and that touching circles are
exactly 2 apart. It then confirms with guaranteed bounds that every other circle is
strictly inside and every other pair strictly apart. Decimals are used only to guess the
certificate, never to check it. A certificate with one number changed is rejected.

### Checked again in Lean

The folder `lean/` states the same results as theorems in Lean 4 with Mathlib. Lean is a proof
checker: it accepts a theorem only after verifying every step down to its axioms. All the
theorems below compile, and they depend only on Lean's three standard axioms (no `sorry`,
no `native_decide`).

`Packable r k` means: there are k points in the plane, each at distance at most `r − 1` from
the origin and at least 2 from each other. That is, k unit circles fit without overlapping
in a circle of radius r. It is the definition Left to Solve uses for OEIS A023393.

- **Every case from 15 to 30 circles, as a decimal bound** (`lean/CirclePacking/Decimal.lean`).
  For example `packable_22 : Packable 5.439718959073 22`. The radius is the best one known,
  rounded up in the twelfth decimal place.
- **The nine exact cases** (`lean/CirclePacking/Exact15.lean` … `Exact30.lean`, for
  15, 16, 17, 18, 19, 20, 21, 27 and 30 circles). For example:

  ```
  theorem packable_17 : ∃ x : ℝ, 14.379519948326 < x ∧ x < 14.379519948327 ∧
      75 * x ^ 13 - 4036 * x ^ 12 + … + 1157627904 * x - 201326592 = 0 ∧
      Packable (1 + √x) 17
  ```

  In words: the polynomial has a root x in that interval, and 17 unit circles fit in the
  circle of radius exactly `1 + √x`.

The Lean files are written by two scripts from the packings and certificates in this
repository (`lean/gen_rational.py`, `lean/gen_exact.py`). The scripts only produce numbers;
Lean checks them. Circles that touch are checked by an exact polynomial identity. Circles
that do not touch are checked by fractions that bracket each quantity.

What the Lean theorems leave out, compared with `verify.py`: they do not say that the
polynomial cannot be factored, that the root in the interval is the only one there, or
which pairs of circles touch. And like everything else here, they say nothing about whether
a smaller circle is possible.

### The radius for 17 circles as one polynomial

Write `x = (R − 1)^2`, where R is the outer radius for 17 circles. Then x is a root of

```
75 x^13 − 4036 x^12 + 96896 x^11 − 1388224 x^10 + 13169152 x^9 − 86003712 x^8
+ 391176192 x^7 − 1241759744 x^6 + 2749235200 x^5 − 4215275520 x^4
+ 4383047680 x^3 − 2948595712 x^2 + 1157627904 x − 201326592 = 0
```

with `x = 14.37951994…`. This polynomial cannot be factored, so 13 is the true degree of x
and 26 is the true degree of R. The larger polynomials (16, 20, 21, 27 and 30 circles) are
in the files.

We have not found the polynomials for 16, 17, 20, 21, 27 or 30 circles written out anywhere
else. The October 2026 paper describes the radii for 16, 17 and 20 by chains of square-root
formulas instead. Our search of the literature was brief, so they may exist somewhere we
did not look.

### What this does and does not show

The method finds the best-known arrangements from scratch, describes them exactly, and in
nine cases proves the description. It gives evidence that nothing better is nearby. It
cannot prove that nothing better exists. That is a different kind of work.

## What is and is not new here

Items 1 to 4 and the exact relations are classical results (Lindemann–Weierstrass,
Niven's theorem, the angle-addition formulas, and the arithmetic of Gaussian integers)
applied to this picture. Nothing in that part is a new theorem. For the packing results, each folder's README says what is
new and what is not.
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
.venv/bin/python packing.py 15 # the method applied to packing 15 circles, start to finish
.venv/bin/python sweep.py 21                              # find the best packing of 21 circles
.venv/bin/python identify.py packings/21_seed2026.json    # look for its exact polynomial
.venv/bin/python certify.py packings/21_seed2026.json 6000  # write the exact certificate
.venv/bin/python verify.py proofs/21.json                 # check the certificate exactly
```

To check the Lean theorems (needs [elan](https://github.com/leanprover/elan); the first run
downloads Mathlib, several gigabytes):

```
cd lean
lake exe cache get     # fetch the prebuilt Mathlib
lake build             # checks every theorem
```

To regenerate the Lean files from the certificates:

```
.venv/bin/python lean/gen_rational.py lean/CirclePacking/Decimal.lean 15 16 17 18 19 20 21 22 23 24 25 26 27 28 29 30
.venv/bin/python lean/gen_exact.py proofs/21.json lean/CirclePacking
```

## Limits

- The tool's relation finder works to 11 digits. Use `relations.py` for exact proofs.
- The path finder gives the shortest route along the circles. Other routes between the
  same two points are not listed.
- "Not a fraction with a small denominator" is numerical evidence, not a proof.

## License

Apache License 2.0. See `LICENSE` and `NOTICE`. You are free to use and adapt this work.
If you pass it on, keep the copyright and `NOTICE` file with it and say what you changed.
