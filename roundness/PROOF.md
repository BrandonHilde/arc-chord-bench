# A closed surface with worst arc ÷ chord below 1.51

For a closed surface, take two of its points. Divide the shortest distance along the surface (arc) by the straight distance
(chord). The largest value over all pairs is the surface's *distortion*. A round ball has π/2 = 1.5708.

**Known before.** S. Baader, L. Studer and R. Züst, *Distortion of spheres and surfaces in space*
([arXiv:1904.07824](https://arxiv.org/abs/1904.07824), 2019), show that a tall cone has 1.552…, and ask as their Question 1 for
the smallest possible value. Every such surface has at least π/(2√2) = 1.1107 (Gromov and Pansu). For convex surfaces
the limit is at least 1.357 ([`LOWER.md`](LOWER.md), new), but the surface below has slight dents, so that limit does not apply to it.

**Result.** Let s = 3√3·xyz, q = x⁴ + y⁴ + z⁴ and

    f(u) = 0.32 s + 0.12 s² + 0.07 (1.5 q − 0.5),    X(u) = exp(f(u)) · u,    |u| = 1.

The surface X, a rounded tetrahedron, has distortion **below 1.51**.

The proof is by computer: `certify.c` covers all pairs of points with about 1.12 million pairs of small patches and proves the
bound on each. It uses ordinary double precision with a safety margin of 1e-9, not exact interval arithmetic. The margin
is far larger than the rounding, including slivers of about 1e-16 between rounded patches. It still proves everything with a margin of 1e-6.
A separate AI review found no error in the proof. It has not been checked by a mathematician, or in Lean.

## Why each step is a proof

Write T = 1.51. Three constants are proved first (`certify constants`), for motion along any great circle at unit speed:
|X″| ≤ B = 7, |X′| ≤ Λ = 1.80, and |X| ≥ 0.81. The program evaluates them on a fine grid and adds a bound for the change between grid
points. That bound uses the first three derivatives of the polynomial f, at most 2.1, 6.78 and 18.84. These come from the fact
that a homogeneous polynomial of degree d with size at most M on the unit ball has j-th derivative at most d!/(d−j)!·M there
(Banach's theorem on symmetric forms; it needs the ordinary Euclidean length). Moving the point and its direction together along a great
circle, f′ then changes at rate at most G₂ + G₁ and f″ at rate at most G₃ + 3G₂ + G₁. Turning the direction adds G₁ and 2G₂.

1. **Length of a short piece.** If a piece of the surface curve X runs over an angle ω, its length is at most
   √(|ΔX|² + B²ω⁴/12). Reason: length² ≤ ω∫|X′|² = |ΔX|² + ω∫|X′ − mean|², and a function that changes at rate at most B
   satisfies ∫|X′ − mean|² ≤ B²ω³/12.
2. **Close pairs.** If the angle ω between the points is at most 0.4, step 1 and chord ≥ 2·0.81·sin(ω/2) give the bound directly.
3. **Other pairs.** For a pair of patches the program picks any path between the centres. It keeps the middle part, and lets
   the first and last pieces run to the actual points p and q. So distance(p, q) ≤ E(p) + middle + E′(q), with E, E′ from step 1.
   Finding a good path needs no proof, because every path gives a true upper bound.
4. **From corners to the whole patch.** Put F = E(p) + middle + E′(q) − T·chord. Along any great circle in p, F″ ≥ −K with
   K = B + T(Λ²/C + B), where C is the least chord for the two patches. If a patch lies within angle R of its centre c, then
   F + K(1 − cos dist(p, c))/cos R is convex along great circles, so its largest value is at a corner. Hence
   F ≤ (largest corner value) + K(1/cos R − 1). The same holds for q. If the result is below 0, the patch pair is proved.
5. **Symmetry.** The surface has the 24 symmetries of the tetrahedron, so p only needs to run over the triangle x ≥ y ≥ |z|.

If a patch pair fails, it is cut into four and tried again. Pairs that never succeed are reported as undecided.

## Checks

| Test | Should be | Was |
|---|---|---|
| This surface, 1.51 | proved | proved, nothing undecided |
| This surface, 1.50 (true value about 1.507) | not proved | not proved |
| Round ball, 1.565 (true value 1.5708) | not proved | not proved |
| Round ball, 1.58, one part in 24 | proved | proved |
| Shortest curve between (1,0,0) and (−1,0,0), different code | below 1.51 | 1.5069, the worst pair known |
| Total area of the proved patch pairs | 2π²/3 = 6.57974 | 6.57974, so none is missing |

Run it with `sh run.sh` (about a minute).

## What is not known

Searches over other shapes, with and without symmetry, found nothing below about 1.50. (Those quick searches
can read about 0.005 too low.) That is evidence, not proof, that the best value is near there. For all closed surfaces the smallest possible
value is between 1.1107 and 1.51. For convex ones it is between 1.357 ([`LOWER.md`](LOWER.md)) and 1.52 ([`CONVEX.md`](CONVEX.md)).
