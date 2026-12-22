# Distortion of closed convex surfaces: results in short

For a closed hypersurface S in R^N, let δ(S) = sup d_S(p, q)/|p − q| over p ≠ q in S, where d_S is the length of a shortest path in S. S. Baader, L. Studer and
R. Züst (*Distortion of spheres and surfaces in space*, [arXiv:1904.07824](https://arxiv.org/abs/1904.07824)) ask: (Question 1) what is the smallest distortion of an n-sphere in R^(n+1)?
(Question 3) can the distortion of an n-sphere in R^(n+k) be √2, or even smaller?

**Theorem 1** ([`LOWER.md`](LOWER.md), Lean: `Roundness.lower_bound`). Let K be a convex body in R^N, N ≥ 2, and θ = arccos(−1/N). Then

    δ(∂K) ≥ cos(θ/2) + (θ/2) sin(θ/2).

This is 1.3573… for N = 3 and more than (1 + π/4)/√2 = 1.2624… for every N. The general limit of Gromov and Pansu is π/(2√2) = 1.1107….

*Idea.* The largest inscribed ball touches ∂K at u and w with u·w ≤ −1/N. Between u and −w there is a direction in which the body reaches equally far, to ρv and −ρv, and the two
touching planes give ρ ≤ 1/sin(θ/2). A path between these points has to go around the ball.

**Theorem 2** ([`HIGHDIM.md`](HIGHDIM.md), Lean: `Roundness.main_theorem`). For every N ≥ 2·10²⁰ the convex hypersurface |x₊|² + 10⁻⁶|x₋|² = 1 in R^N has distortion at most 1.4 < √2. So the answer to
Question 3 is yes, already for k = 1.

**Theorem 2′** ([`ALMOST.md`](ALMOST.md), written proof with a finite computer check in C). Let C = {x ∈ R^N : all xᵢ ≤ 0, |x| ≤ 10⁹} and N ≥ 10³¹. The boundary of C + (unit ball) has distortion below 1.27. With Theorem 1,
the smallest distortion of closed convex hypersurfaces over all dimensions is between 1.2624 and 1.27.

**Theorem 3** ([`PROOF.md`](PROOF.md), computer proof in C). An explicit rounded tetrahedron in R³, not quite convex, has distortion below 1.51.
An explicit convex one has distortion below 1.52 ([`CONVEX.md`](CONVEX.md)). The best value in the paper is 1.552….

| | Lower limit | Upper limit |
|---|---|---|
| convex surfaces in R³ | 1.3573 | 1.52 (before: 1.552…, cone, 2019 paper) |
| convex hypersurfaces, all dimensions | 1.2624 | 1.27 (1.4 in Lean) |
| all closed surfaces in R³ | 1.1107 (Gromov, Pansu) | 1.51 |

**Status.** Theorems 1 and 2 are fully proved in Lean 4 with Mathlib, using only its standard axioms. Theorems 2′ and 3 use ordinary floating point with a safety margin. No mathematician has reviewed any of this. We found
no earlier version of these results. We have not read Gromov's book, or V. A. Zalgaller's 1948 paper on a closely related question.

    cd lean && lake build Roundness                          # Theorems 1 and 2
    cd roundness && sh run.sh && sh run.sh 1.52 convex       # Theorem 3, about two minutes on 6 cores
    cd roundness && PYTHON=../.venv/bin/python sh run_highdim.sh     # extra checks of Theorem 2
