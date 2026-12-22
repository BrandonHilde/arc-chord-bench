# A convex surface with worst arc ÷ chord below 1.52

The surface in [`PROOF.md`](PROOF.md) is below 1.51 but has slight dents. This page gives a surface **without dents**.

**Known before.** The best convex example we found is the tall cone of S. Baader, L. Studer and R. Züst, with 1.552…
([arXiv:1904.07824](https://arxiv.org/abs/1904.07824), 2019). A round ball has 1.5708.

**Result.** Let s = 3√3·xyz, Q = 1.5(x⁴ + y⁴ + z⁴) − 0.5 and

    f(u) = 0.241 s + 0.093 s² + 0.0685 Q + 0.026 s³ + 0.025 s Q,    X(u) = exp(f(u)) · u,    |u| = 1.

The surface X is the boundary of a convex body, and for every two of its points the distance along it is **below 1.52** times the straight distance.

With the lower limit in [`LOWER.md`](LOWER.md), the smallest possible worst ratio of a closed convex surface in ordinary space is now known to be **between 1.357 and 1.52**.
Before, the limits we found were 1.111 and 1.552.

The proof is by computer, in ordinary double precision with a safety margin, like the one in `PROOF.md`. It is not in Lean, and no mathematician has reviewed it.

## Why it is convex

Let g(x) = |x|·exp(−f(x/|x|)). The body is the set g ≤ 1, and g(tx) = t·g(x) for t > 0. So the body is convex if g is convex, and g is convex if its second derivatives are never negative.
In the direction of u they are 0. At u, along a great circle with unit direction e, they are

    exp(−f)·(1 + f′² − f″),

where f′ and f″ are the derivatives of f along that circle. So it is enough that 1 + f′² − f″ > 0 for every u and e. For fixed u, the least value over e is the smaller eigenvalue of a 2 × 2 matrix.
`certify convex` computes it at the centre of a small cell. When point and direction move together along a great circle, the expression changes at a rate of at most
G₃ + 3G₂ + G₁ + 2|f′|(G₂ + G₁), where G₁, G₂, G₃ bound the first three derivatives of the polynomial f. If the value at the centre is larger than that rate times the radius of the cell, the cell is
proved. If not, it is cut into four. About 9 million cells cover the symmetry triangle and all are proved. The least value is about 0.010.

## Why the ratio is below 1.52

This is the same program and the same argument as in `PROOF.md`, with the constants |X″| ≤ 5.8, |X′| ≤ 1.60 and |X| ≥ 0.83, which it proves first. It covers all pairs of points with about 543,000 pairs of patches.

## Checks

| Test | Should be | Was |
|---|---|---|
| All pairs, 1.52 | proved | proved, nothing undecided |
| All pairs, 1.51 | not proved | not proved |
| Shortest curve between (1,0,0) and (−1,0,0), different code | below 1.52 | 1.5141, the worst pair known |
| Total area of the proved patch pairs | 2π²/3 = 6.57973627 | 6.57973627, so none is missing |
| 4 million midpoints of chords, different code | inside the body | all inside (for the surface in `PROOF.md` some are outside) |
| First and second derivatives of f in the program against differences of f | equal | largest difference 4e-7 |

Run it with `sh run.sh 1.52 convex` (about half a minute).

## How it was found

A search over the five coefficients, keeping the surface convex, ended at nearly the same shape from six starting points. With only the first three terms the best was about 1.518. So more terms would
probably lower the value a little further. The best convex shape seems to lie at the edge of being convex: parts of it are almost flat.
