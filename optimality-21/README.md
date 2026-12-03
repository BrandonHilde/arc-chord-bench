# Is the best-known packing of 21 circles optimal? An independent re-check

On 3 December 2026 GitHub user 555tery posted a candidate computer-assisted proof that the best-known
packing of 21 unit circles in a circle, of radius 5.2523174750102422915…, cannot be improved
([research page](https://github.com/555tery/quandle-orbit-series/issues/113)). The proof is theirs.
This folder holds our re-check of it. Done with an AI assistant (Claude).

**Result.** We found no error. Their computation replays, and a second program written from the
mathematics, sharing no code with theirs, reaches the same conclusion at every step. This is not a
referee's acceptance and not a formal proof.

Archive checked: `n21_exact_optimum_candidate_issue113.zip`, SHA-256
`30a545595e13c09f9565f4e122ae95cafa2c0888af27759901f5adfaa6aee290`.

## The argument in brief

Centres of the circles are 21 points within distance b = R − 1 of the origin, pairwise at least 2 apart.

1. Points far enough out can be pushed onto the boundary without breaking any distance. That leaves
   m outer points on the boundary and 21 − m inner points; only m = 8 … 13 is possible.
2. For fixed distances of the inner points from the origin, "can the angles be chosen?" is a system
   of difference constraints, which is impossible exactly when it has a positive cycle. A search over
   boxes of inner distances discards every box that has a positive cycle for bounds valid on the
   whole box. There are 41,158 arrangements of outer points between inner points to go through.
3. Five of the six values of m are impossible at radius 5.2523174751. For m = 13 everything that
   survives lies within 10⁻⁵ of the known packing.
4. Near the known packing, an exact argument (a contraction for the root, and positive multipliers for
   the minimum) shows that no packing in that neighbourhood has a smaller radius.

## What we did

**Read and replay.** Every step of the proof document was re-derived by hand, and every script on the
replay path was read. The replay reproduces their results: 36,208 classes of the five impossible
profiles with nothing left over, 4,943 of 4,950 classes for m = 13, and byte-identical output for the
exact local step (`logs/replay_global.log`, `logs/replay_cover.log`).

**Independent program** (`recheck/`). Different on purpose: radial grid 300 (theirs 256 and 1024),
angle unit 10⁻⁹ and 10⁻¹² rad (theirs 10⁻⁸ and 10⁻¹⁶), cosine bounds from interval arithmetic (theirs
Taylor polynomials), π from hard-coded digits (theirs Machin's formula), its own pruning loop, and a
second stage in which all 20 non-central points are vertices of one constraint graph (theirs reduces
to the inner points) and each box is refined until it is discarded or certified inside the local ball.

| step | script | result |
|---|---|---|
| m = 8, 9, 10, 11, 12 | `recheck21.py run` | all 36,208 classes impossible (`logs/recheck_global.log`) |
| m = 13 | `recheck21.py run` | 4,943 of 4,950 classes impossible; the same seven remain |
| the seven remaining classes | `fine21.py` | 3,449 boxes; all discarded or certified within 10⁻⁵ of the known packing (`logs/recheck_fine.log`) |
| local step | `local21.py` | unique root, valid packing, local minimum: all certified in exact arithmetic (`logs/recheck_local.log`) |

Total running time about 12 minutes on a laptop.

**Other checks** (`my-checks/`).
- `burnside.py`: the number of arrangements, counted by Burnside's lemma, is 41,158.
- `crosscheck_poly.py`: their root (bracket of width 2·10⁻⁴⁸) lies inside the interval of our Lean
  theorem `packable_21`, and our polynomial changes sign across it.
- Soundness tests: 1,300 real packings (300 variants of the known packing, and 1,000 tight packings at
  larger radii, `cfg_*.json`) were followed down the search tree of both programs. Neither program
  ever discarded a box containing a real packing. Two deliberately broken copies of their code were
  caught on every packing (`track.py`).

## What this does not establish

- **It is the same argument.** A second program catches programming mistakes, not a flaw in the
  reasoning that both programs implement. For the reasoning there is only our reading of it.
- **It is not a clean-room implementation.** The second program was written after reading theirs, by
  the same AI assistant, and uses two data files from their archive: the rational coordinates of the
  known packing and the rational matrix used in the local step (both verified exactly).
- **The soundness test is coarse.** A third broken copy, with one angle bound wrong by 3·10⁻⁵ rad, was
  not caught. The test finds structural mistakes, not small rounding mistakes.
- **No real packing with 8 outer and 13 inner points** was generated for the soundness test.
- **Published results are taken on trust**: the optimal radii for 2 to 14 circles. The 14-circle
  result, which rules out 14 or more inner points, is recent (Ekanayake and LaFountain, 2024).
- Agreement of their root with ours is to 47 digits, not a proof that the two numbers are equal.

## Run it

```
python3 -m venv .venv && .venv/bin/pip install numpy numba mpmath scipy
# put upper_certificate.json and local_exact_data.json from their archive (folder n21_phase) into their-archive/
cd recheck
for m in 13 12 11 10 9 8; do ../.venv/bin/python recheck21.py run 4.2523174751 300 $m; done
../.venv/bin/python fine21.py leaves && ../.venv/bin/python fine21.py refine      # about 7 minutes
../.venv/bin/python local21.py
../.venv/bin/python recheck21.py selftest 4.50 300 ../my-checks/cfg_4.50.json     # real packings must survive
```

`my-checks/track.py` needs a copy of their modules; see the comment at its top.
