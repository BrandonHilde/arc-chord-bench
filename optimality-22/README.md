# Is the best-known packing of 22 circles optimal? An independent re-check

On 3 December 2026 GitHub user 555tery posted a candidate computer-assisted proof that the best-known
packing of 22 unit circles in a circle cannot be improved
([research page](https://github.com/555tery/quandle-orbit-series/issues/113)). The proof is theirs.
This folder holds our re-check. Done with an AI assistant (Claude).

**Their claim.** The smallest radius R₂₂ satisfies L < R₂₂ ≤ U with

    L = 5.43971895907221345548572088220456245009053985410225
    U = 5.43971895907221345548572088220456245009053985410226

U is the radius of an explicit rational packing. The claim fixes the radius to 50 digits; it does not
identify the exact algebraic number, and their README says so.

**Result of the re-check.** We found no error. A second program, sharing no code with their search,
reproduces the whole case analysis, and their lower-bound certificate still passes when it is fed
the output of that second program instead of their own. This is not a referee's acceptance and not a
formal proof.

Archive checked: `n22_full_research.zip`, SHA-256
`b7a2d4815ecad1ce65607cf11c91caff91222b41eeb3991a4520f89c67a48adc`.

## The argument in brief

Notation as in [`../optimality-21/`](../optimality-21/README.md): after pushing the far points to the
boundary there are m outer and 22 − m inner points, and for fixed distances of the inner points the
angles are governed by difference constraints.

1. At the test radius 5.4397189591, slightly above the best-known radius, every arrangement is
   impossible except one: 13 outer and 9 inner points with gaps (1,1,1,2,2,1,1,2,2).
2. For that arrangement, the distances of the nine inner points from the centre are confined to a
   small box (two mirror-image boxes).
3. A packing with a smaller radius can be scaled into one at the test radius with the same
   arrangement and the same relative distances. So its inner distances lie in that box too.
4. Ten angle inequalities, linearised on the box with exact error bounds, contradict each other at
   the radius L. Hence no packing has radius L or less.

## What we did

**Read and replay.** The three final checks in their archive replay here: the rational upper
witness (`verify_upper.py`), the lower-bound certificate on their box (`lower.py`, including that all
1,072,189 of their surviving boxes lie in the two mirror-image boxes), and the local algebraic
check. We read `lower.py` line by line and re-derived step 3 and the ten inequalities by hand.

**Independent search** (`recheck/`, the program from `optimality-21` extended; grid 300).

| outer + inner | classes | result |
|---|---|---|
| 2+20 … 11+11 | 56,532 | all impossible |
| 12+10 | 14,938 | 14,932 impossible at grid 300; the other 6 impossible at grid 4,800 |
| 13+9 | 11,410 | 11,408 impossible at grid 300; class 11344 impossible at grid 76,800 |
| 13+9, class 11405 | 1 | survives, as it must; confined to two mirror-image boxes at grid 1,228,800 |

About 2 hours on a laptop (`logs/recheck_global.log`, `logs/refine_*.log`). The two classes left by the
coarse search with 13 outer points are the same two as in their archive, with the same numbering.
Fewer than 2 outer points is impossible by area: 21 unit circles do not fit in radius 4.54.

**Their certificate on our box** (`recheck/cert_on_my_hull.py`). Our box for class 11405 contains
theirs and is up to 6·10⁻⁵ wide. Their unchanged `lower.py`, given our box, reaches the same
contradiction at the same radius L in seven steps (`logs/cert_on_my_hull.log`).

**Soundness tests.** Real packings were followed down our search and must never be discarded: 1,166
runs of the windowed refinement (`selftest_windows.py`) on tight packings of 21 points at three radii,
on 290 variants of the best 21-packing and on 40 copies of the best 22-packing, at grids up to
1,228,800; none was discarded. The best-known 22-packing lies inside our box.

## What this does not establish

- **It is the same argument.** A second program catches programming mistakes in the search, not a
  flaw in the reasoning. For the reasoning there is only our reading of it.
- **Their own global search was not replayed.** Only its three final checks were. Their newer
  "triple-graph" search code was not read. Our program covers the same cases by a slower, simpler
  route (it goes through the arrangements one by one).
- **Step 4 is theirs.** We read it and ran it on our own box, but did not rewrite it.
- **Fine tables use double precision with a margin.** At grids above 300, angle bounds are computed
  in double precision minus 3·10⁻⁹ rad (rounding errors there are below 10⁻¹⁰), entries near the
  singular cases are computed exactly, and a random sample of every table is verified exactly.
  The grid-300 tables are exact.
- **Published results are taken on trust**: our search uses the optimal radii for 2 to 14 circles.
- The local algebraic check and the identification of the exact optimum were not audited beyond
  replaying them. The 50-digit bracket does not depend on them.
- It is not a clean-room implementation: written by the same AI assistant after reading their
  21-circle code.

## Run it

```
python3 -m venv .venv && .venv/bin/pip install numpy numba mpmath
cd recheck
for m in 2 3 4 5 6 7 8 9 10 11 12 13; do ../.venv/bin/python recheck.py run 4.4397189591 300 22 $m; done
for i in 14392 14480 14514 14522 14533 14539; do ../.venv/bin/python refine22.py 4.4397189591 300 22 12 $i 4; done
../.venv/bin/python refine22.py 4.4397189591 300 22 13 11344 3
../.venv/bin/python refine22.py 4.4397189591 300 22 13 11405 3 split
# unpack n22_cycle_certificate.zip from their archive into their-archive/, then:
../.venv/bin/python cert_on_my_hull.py ../their-archive/n22_certificate refine_13_11405.json
../.venv/bin/python selftest_windows.py 4.4397189591 1228800 cfg22_opt.json
```
