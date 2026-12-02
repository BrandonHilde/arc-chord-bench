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

## What is and is not new here

Items 1 to 4 are classical results (Lindemann–Weierstrass, Niven's theorem, and the
arithmetic of Gaussian integers) applied to this picture. Nothing here is a new theorem.
The repository is offered as a way to see those results in one concrete drawing and to
test ideas about it quickly and honestly.

## Run the scripts

```
python3 -m venv .venv
.venv/bin/pip install -r requirements.txt
.venv/bin/python explore.py    # the six findings above, at 60 to 320 digits
.venv/bin/python recheck.py    # the delicate checks again at 2,000 digits, plus exact proofs
.venv/bin/python figure.py     # ratios for one sample drawing; writes shape.svg
```

## Limits

- The tool compares two points on the same circle only. Paths that switch from one circle
  to another are not included yet.
- "Not a fraction with a small denominator" is numerical evidence, not a proof.

## License

Apache License 2.0. See `LICENSE` and `NOTICE`. You are free to use and adapt this work.
If you pass it on, keep the copyright and `NOTICE` file with it and say what you changed.
