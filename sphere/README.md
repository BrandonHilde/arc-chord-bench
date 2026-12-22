# Points on a sphere: curvature always wastes room

How many points fit on a sphere if any two must be at least a given distance apart? This is the Tammes problem (1930). The answer
is known exactly only for up to 14 points and for 24. This folder has a new general limit for large numbers of points.

**Status (22 December 2026): proved in Lean.** The theorem is `sphere_bound` in
[`SphereGeneral.lean`](../lean/CirclePacking/SphereGeneral.lean). Lean has checked every step for every radius and every set of points, with no gaps
and only its three standard axioms. The proof in words is in [`PROOF.md`](PROOF.md), about two pages. Both were found and written by an AI model
(Claude) working with the repository owner. A second AI model re-derived the proof in words and found one false sentence, which is repaired.
No mathematician has reviewed this yet.

## The statement

Take a sphere of radius R and points on it with straight-line distances of at least 2. Then the number N of points satisfies

    N ≤ (2π/√3)·R² − c·R + 3.6,      c = 3π(2 − √3)/√69 ≈ 0.304.

The first term is what a perfect honeycomb would give. The general limit of László Fejes Tóth (1943) has the same first term and no term with R.
So the new limit is stronger from 839 points on, and the difference grows like 0.16·√N:

| points | at the largest spacing the 1943 limit allows, the new limit allows |
|---|---|
| 1,000 | 999 |
| 5,000 | 4,993 |
| 10,000 | 9,988 |
| 100,000 | 99,954 |

## Why: a honeycomb cannot follow a curved surface

Walk around a circle on a globe and keep facing "the same way" at every step. When you are back at the start, you face another way. The angle is the
area you walked around, measured on a globe of radius 1. A honeycomb looks the same only after a turn of 60°. So it cannot stay perfect all along
the circle: somewhere the rows must change direction, and that needs gaps.

1. **Every circle must pay.** Take circles that enclose an angle of about 30°, the worst case for a honeycomb. The triangles between neighbouring points
   that the circle crosses must together turn the rows by that much.
2. **Turning costs area.** Any triangle that turns the rows by some angle is larger than the perfect triangle by at least a set amount per degree. This is the
   interior lemma from [`../turning/`](../turning/README.md), proved in Lean.
3. **Average over all circles of this size.** This gives a total waste that grows like the radius R.

There is no wall here, so the proof is much shorter than the one for circles in a circle.

## What was checked, and how

| part | how |
|---|---|
| the theorem, for every radius and every set of points | Lean, `sphere_bound` |
| the comparison with the 1943 limit (839 points) | calculated with the 1943 formula; not in Lean |
| every step, on actual point sets | `check_sphere.py`: 15 sets with 65 to 2,657 points, every step holds. Sets that break the assumptions fail, as they should. A test, not a proof |

## The Lean proof

It uses no convex hull and no topology. A face is a triple of points with all other points below its plane.

| file in `lean/CirclePacking` | content |
|---|---|
| `SphereMeasure` | the size of a cap, and how often a random circle separates two points |
| `SphereFaces` | the faces: each side has a face on both sides; the two opposite angles are not both obtuse |
| `SphereCurvature` | the curvature at a point is the chance to be the highest point in a random direction; total 4π; 2N − 4 faces; turning around any set of points |
| `SphereAverage`, `SphereMean` | the average over all circles of one size |
| `SphereTriangle` | the price of a turned triangle, and what is passed across long sides |
| `SphereArea` | the faces together are not larger than the sphere |
| `SphereBound` | the numbers |
| `SphereGeneral` | from any set of points to points in general position, and the theorem |

One step differs from the proof in words. There, the area of the faces is at most the area of the sphere because moving each point of the sphere to the
nearest point of the solid shortens distances. In Lean, the cone over each face is weighed with (1 + |z|)·exp(−|z|). The cones do not overlap, and each
weighs at least as much as its share of the sphere.

## Limits

- Below 839 points the 1943 limit is stronger, so this says nothing new there.
- It does not settle the best arrangement for any number of points.
- It shows that at least about 0.16·√N points are lost. The best general construction known to us (Habicht and van der Waerden, 1951) loses
  about N^(2/3). The truth is somewhere between.

## What is new, and what is not

Not new: the 1943 limit and its proof by triangles; the use of the empty circles; that a honeycomb on a sphere needs defects. Physicists have
studied this for a long time and saw chains of defects ("grain boundary scars") on small spheres in 2003
([Bausch and others](https://arxiv.org/abs/cond-mat/0303289)). For another way of placing points, optimal quantizers, there are recent
theorems on the number of defects on a flat closed surface ([Tisdell, Choksi and Lu](https://arxiv.org/abs/2503.22680)), with the sphere named as future work.

Ours, as far as we know: a limit for points on a sphere whose gain over the 1943 limit grows with N, and the short averaging argument. R. M. Robinson (1961)
also improved the 1943 limit. We have not been able to read that paper. The descriptions we found suggest that it looks at each point and its
neighbours only, which could gain no more than a fixed number of points. The search was not exhaustive.

## Run it

```
../.venv/bin/python check_sphere.py 1
```
