# A round wall always wastes a fixed share of its edge bonus

This folder has one general statement about packing n equal circles in a circle, for all large n at once.

**Status (21 December 2026):** a paper proof ([`PROOF.md`](PROOF.md)). Its inequalities are proved in Lean; the part that
joins them together is not. A second reader (an AI model) checked the proof line by line,
wrote an independent program for the main inequality, and found one gap, now filled. The whole proof is not in Lean and has not been peer
reviewed by a mathematician.

## The statement

Let the circles have radius 1 and the outer circle radius R, and write b = R − 1. The classical limit (Oler, 1961) is

    n ≤ πb²/(2√3) + (π/2)·b + 1.

The first term is what a honeycomb gives in the middle. The second is an edge bonus: circles pushed up against a wall
need less room. The bonus is fully earned only when the honeycomb rows run along the wall.

**Theorem.** For all large b,

    n ≤ πb²/(2√3) + (π/2 − ε)·b + C,    ε = √3(√3 − √2)(√2 − 1)(2 − √3) = 0.0611…

for some constant C. So at least 3.9% of the edge bonus is lost in every large round packing, however cleverly it is
arranged. Put the other way, for large n the outer radius must be larger than Oler's limit allows by at least about 0.0337.

## Why: the arc turns and the chords cannot

Going round the wall, its direction turns through a full circle. A honeycomb looks the same only after a turn of 60°. So
it cannot follow the wall all the way round. Either its rows meet the wall at an angle, which wastes room at the wall, or
the rows change direction inside, which needs gaps in the honeycomb. The proof puts a price on both:

1. **At the wall.** An edge between neighbouring wall circles that is tilted against the wall wastes at least a set amount of area.
2. **Inside.** Join neighbouring centres into triangles. A perfect honeycomb has equal-sided triangles. Any triangle that turns the
   row direction by some angle wastes at least a set amount of area per degree. The cheapest one is half a square.
3. **Every straight line across the circle** meets the wall at two places where the wall points in different directions. The
   difference has to be made up by tilts at the two ends and turns in between. Adding this up over all lines gives a total
   waste that grows in proportion to b.

## What was checked, and how

| part | how |
|---|---|
| the argument | on paper, `PROOF.md` |
| waste per turned triangle (interior lemma, the main inequality) | Lean, `interior_lemma`; and separately `interior_lemma.py`, interval arithmetic, 3 seconds |
| empty disks at the wall have far-away centres (section 1) | Lean, `empty_disk`, `cos_ge`, `in_cap` |
| edges at the wall are never steeper than 60° (section 3) | Lean, `chord_tilt`, `inner_side` |
| waste at the round wall, with an explicit error 4/b (section 5) | Lean, `wall_edge` |
| the turning constant J (section 7) | Lean, `turning_constant` |
| the final constant | Lean, `epsilon_eq`, `epsilon_gt` |
| every step, on 33 actual packings | `check_steps.py`, logs in `logs/`; a test, not a proof |

The Lean files are `Turning.lean`, `TurningInterior.lean`, `TurningWall.lean` and `TurningConstant.lean` in `lean/CirclePacking/` (no `sorry`, standard axioms only).

**Not in Lean yet**, so the theorem itself is not a Lean theorem: triangulating the centres, stripping the wall triangles, the
counting identity (section 4), the averaging over lines (section 7), and putting the pieces together.

## Limits

- **It says nothing about a particular n**, such as 23 or 30. The constant C and the starting size are not worked out.
- **The constant is far from the truth.** Write the count as πb²/(2√3) + c·b + 1. Oler allows c up to 1.571 and this theorem 1.510 for
  large b. Among the record packings with 1,000 to 5,000 circles listed on Packomania, the largest c is 0.567. Most of the gap is still open.
- It is a limit on what is possible. It does not produce packings.

## What is new, and what is not

Not new:

- Oler's inequality (1961), its proof by triangles (Folkman and Graham, 1969), and Delaunay triangulations.
- Removing the flat triangles near the wall by following longest edges. A December 2026 preprint on triangular containers
  (Wang, Yue and Zeng, [arXiv:2612.21789](https://arxiv.org/abs/2612.21789)) uses the same device and credits it to C. Davis. We found our version before
  reading theirs, but theirs is earlier.
- The idea that a change of lattice direction costs energy. It is standard in the mathematics of crystals, for example De Luca, Novaga and
  Ponsiglione ([arXiv:1805.08472](https://arxiv.org/abs/1805.08472)) and Friedrich, Kreutz and Schmidt ([arXiv:2006.01558](https://arxiv.org/abs/2006.01558)). Those papers are about free clusters, not containers.

Ours, as far as we know: the statement that a round container must lose a fixed share of the edge term, with an explicit constant, and the
sharp price per turned triangle. We looked for it in the literature and did not find it. The search was not exhaustive, and
Böröczky's book *Finite Packing and Covering* (2004), a likely place for related results, was not available to us.

## Run it

```
../.venv/bin/python interior_lemma.py       # the second check of the interior lemma
../.venv/bin/python check_steps.py 1 hex    # the steps on honeycomb packings; also: ring, random
```
