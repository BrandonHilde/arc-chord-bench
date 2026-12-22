# A round wall always wastes a fixed share of its edge bonus

This folder has one general statement about packing n equal circles in a circle, for all n at once.

**Status (22 December 2026): proved in Lean, completely.** The theorem is
[`turning_bound`](../lean/CirclePacking/TurningTheorem.lean) (for points) and `unit_circles` (for circles), with no `sorry` and only
the three standard axioms. The written proof is in [`PROOF.md`](PROOF.md). It was found and written by an AI model (Claude) working
with the repository owner. No mathematician has reviewed it yet. What Lean checks is that the statement follows from the axioms.
Whether it is new, and how it is described here, is not something Lean can check.

## The statement

Let the circles have radius 1 and the outer circle radius R, and write b = R − 1. The classical limit (Oler, 1961) is

    n ≤ πb²/(2√3) + (π/2)·b + 1.

The first term is what a honeycomb gives in the middle. The second is an edge bonus: circles pushed up against a wall
need less room. The bonus is fully earned only when the honeycomb rows run along the wall.

**Theorem.** For every b ≥ 10,

    n ≤ πb²/(2√3) + (π/2)·b + 1 − ε·(b − 10),    ε = √3(√3 − √2)(√2 − 1)(2 − √3) = 0.0611…

This is Oler's limit with something taken off, so it is stronger than Oler's for every b > 10, which means **for every n ≥ 108**.
From b = 26.4 on (about 670 circles) it takes off at least one whole circle. As n grows, the part of the edge bonus that is lost
tends to 3.9%, however cleverly the circles are arranged.

Read the other way, it says how large the outer circle must be:

| n | R by Oler | R by this theorem | best known packing |
|---|---|---|---|
| 108 | 11.0305 | 11.0306 | 11.524 |
| 200 | 14.972 | 14.981 | 15.463 |
| 1,000 | 33.335 | 33.358 | 33.942 |
| 5,000 | 74.383 | 74.412 | 75.029 |

The gain in R tends to 0.0337. The best known packings are the records listed on Packomania.

For b below 10 there is a version with a larger constant that holds for every b ≥ 0 (`turning_bound_all`):
n ≤ πb²/(2√3) + (π/2 − ε)·b + 16. For small b it is weaker than Oler's.

An earlier version of this page (21 December 2026) had 2000 in place of this 16, and was stronger than Oler's only from about a
billion circles on.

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
| **the whole theorem** | Lean, `turning_bound`, `turning_bound_all`, `unit_circles` |
| the proof for large b, in words | on paper, `PROOF.md` sections 1–9; read line by line by a second AI model, which found one gap, now filled |
| the version with explicit numbers, in words | on paper, `PROOF.md` section 12; checked only through the Lean proof |
| the number of triangles (section 4) | Lean, `count`, from angles alone |
| adding up over all lines (sections 7 and 12) | Lean, `direction`, `average` |
| waste per turned triangle (interior lemma, the main inequality) | Lean, `interior_lemma`; and separately `interior_lemma.py`, interval arithmetic, 3 seconds |
| what an edge at the wall costs, with every error term (section 12) | Lean, `round_bound`, `leaf_main`, `flat_num`, `steep_num`, `Leaf.cost` |
| the turning constant J (section 7) | Lean, `turning_constant` |
| the final constant | Lean, `epsilon_eq`, `epsilon_gt` |
| the steps for large b, on 33 actual packings | `check_steps.py`, logs in `logs/`; a test, not a proof |
| the final formula, on real packings | the 2,637 Packomania records with b ≥ 10, and 4.1 million honeycomb pieces: none has more circles than allowed, and the closest is 9 below the limit; a test, not a proof |

The Lean files are `lean/CirclePacking/Turning*.lean`, about 4,900 lines. Read `TurningTheorem.lean` for the statement and
`TurningMain.lean` for how the pieces fit. To check it yourself, run `lake build CirclePacking.TurningTheorem` in `lean/`, and put
`#print axioms CirclePacking.Turning.turning_bound` in a file that imports it.

## Limits

- **It says nothing new below 108 circles**, so nothing about 23 or 30.
- **It does not settle any n.** Between this limit and the best known packings there is still a wide gap. Write the count as
  πb²/(2√3) + c·b + 1. Oler allows c up to 1.571 and this theorem 1.510 for large b. Among the record packings with 1,000 to 5,000
  circles listed on Packomania, the largest c is 0.567.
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
