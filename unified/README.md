# One rule for every packing: the full-turn rule

This folder looks for a single statement that covers every case of the problem "fit n circles of
radius 1 into the smallest outer circle", instead of treating each n on its own.

Short version:

- There is one rule that every packing of every size obeys, and it is built from one function.
- Used in its simplest form, by hand, it gives the exact best radius for 2 to 9 circles and a lower
  bound within about 5% of the best known radius for 10 to 30 circles.
- The rule is an exact test, and that is now proved in Lean for every n at once: n circles fit
  exactly when distances from the middle can be chosen so that every loop obeys the rule
  (`packable_iff_loops` in `lean/CirclePacking/Loops.lean`).
- Lean also checks the general facts and the exact best radius for 2 to 9 circles
  (`lean/CirclePacking/Unified.lean`).
- There is no single formula for the best radius. The rule explains why: each n settles into its own
  pattern of loops, and the patterns do not repeat in a regular way.
- The general facts used here are not new. They are the ones behind the recent computer proofs for
  15 to 22 circles. What is ours is listed under "What is new here" below.

## The rule

Write `b = R - 1`. Every centre lies within `b` of the middle, and any two centres are at least 2
apart.

Take two circles whose centres are at distances `r` and `s` from the middle. If they touch, the angle
between them, seen from the middle, is

    θ(r, s) = arccos( (r² + s² − 4) / (2 r s) )

(when `r + s ≥ 2` and `|r − s| < 2`; if `|r − s| ≥ 2` they cannot get in each other's way and θ = 0).
If they do not touch, the angle between them is larger than θ(r, s).

**Full-turn rule.** List any of the circles in the order they appear going once round the middle.
Then the angles θ between neighbours in the list add up to at most one full turn, 2π. They add up to
exactly 2π when each circle in the list touches the next.

Three special cases of the same function do most of the work:

| name | value | meaning |
|---|---|---|
| α | θ(b, b) = 2 arcsin(1/b) | angle taken by one circle on the wall |
| h(r) | θ(r, b) | angle an inner circle at distance r keeps clear on each side of it on the wall |
| D(r, s) | θ(r, s) | angle two inner circles keep between them |

α is the angle whose chord is 2 on a circle of radius b. So the first case of the rule, for a ring of
n circles on the wall, is "n chords of length 2 whose arcs make up the whole circle", which gives
`R = 1 + 1/sin(π/n)`. This is the arc-and-chord comparison that the rest of this repository is about.

## The rule is the whole problem

The rule is not only something every packing obeys. It decides exactly which packings exist.

**Theorem** (`packable_iff_loops`, proved in Lean for every n and every b). n unit circles fit in a
circle of radius `1 + b` exactly when numbers `ρ_1, …, ρ_n` between 0 and b can be chosen so that
every closed loop through 1, …, n satisfies

    (sum of θ(ρ_i, ρ_j) over the steps i → j of the loop)  ≤  2π × (number of steps that go backwards).

Here `ρ_1, …, ρ_n` are the distances of the centres from the middle, listed in the order the centres
appear going round. A loop is any closed walk through the indices; a step from a later index to an
earlier one has passed the starting direction, so it earns a full turn. If `ρ_i + ρ_j < 2` the two
circles cannot both be there, and θ is set to a value that makes the two-step loop fail.

So the 2n coordinates of a packing can be replaced by n distances, and all of the geometry by one
inequality per loop. The proof has two parts:

1. Two centres at distances r and s, with directions Δ apart, are at least 2 apart exactly when
   `θ(r, s) ≤ Δ ≤ 2π − θ(r, s)` (`polar_iff`).
2. A system of inequalities `c(u, v) ≤ x_v − x_u` has a solution exactly when no closed loop has a
   positive total (`exists_potential`, by removing one unknown at a time).

What the theorem does not do: it does not say which distances to choose. Finding them, or showing
none exist, is the search described below.

## A consequence for every best packing: a tight loop

**Statement.** Take n ≥ 2 circles packed in the smallest possible outer circle, and list them in
order round the middle. Then some loop through at least two of them, including at least one circle
on the wall, obeys the rule with exact equality. Along that loop each circle touches the next, or
lies in exactly the same direction from the middle, at least 2 farther out or farther in.

So every best packing, for every n, contains a closed chain of circles going round the middle that
is held shut and includes a wall circle. This is the general fact behind the observation further
down that the outer ring of the known packings closes up.

**Proof** (on paper; not yet checked in Lean). Let b be the smallest value and `ρ` the distances.
Suppose every loop with at least two circles that passes through a wall circle had a strictly
negative total. A loop total is the sum of the totals of loops that visit no circle twice, and there
are finitely many of those, so it is enough to look at them. No wall circle i has `ρ_i + ρ_j = 2`
with another circle j, because then the two-step loop i → j → i would total exactly zero. Away from
that case θ is continuous. So lower the distance of every wall circle from b to b − ε and leave the
others alone: for small ε the loops through wall circles stay negative, the loops that avoid them do
not change, and every distance is at most b − ε. By the theorem above the circles then fit in radius
`1 + b − ε`, which contradicts the choice of b. So some such loop totals exactly zero. In a packing
each step of a loop asks for at most the angle actually there, and the actual angles of a loop add up
to the full turns it earns; a total of zero forces equality at every step, which means touching, or
the same direction when θ = 0. ∎

This is the loop form of a standard fact (a best packing cannot be loosened), so we do not claim it
is new. It needs the smallest radius to exist, which follows from compactness.

## Going in one layer: peel and wrap

Two general statements relate a packing to a smaller one. Both are proved in Lean for every n
(`lean/CirclePacking/Shells.lean`).

- **Peel** (`Packable.peel`). If n circles fit in radius `1 + b` with b ≥ 2, then `n = m + k`, where m
  circles fit on the wall (`m α ≤ 2π`) and k circles fit in radius `1 + b − 4/b`.
- **Wrap** (`Packable.wrap`). If k circles fit in radius `b − 1` and a ring of m circles fits on a
  circle of radius b (`b sin(π/m) ≥ 1`), then `k + m` circles fit in radius `1 + b`.

So going in by one layer, the radius drops by at least `4/b` and at most 2. Peel on its own is a
weak bound for larger n; the angle budget below is what makes it sharp for small n.

## Three general facts and a bound

1. **Pushing out.** A centre at distance at least `q = b − 4/b` from the middle can be moved straight
   out to the wall without coming closer than 2 to any other centre. So every packing can be
   rearranged so that each centre is on the wall, at the middle, or closer than `q` to the middle.
2. **Wall count.** `m` circles on the wall need `m α ≤ 2π`.
3. **Angle budget.** After the rearrangement in fact 1, with `m` circles on the wall and the other
   centres at distances `r_i`:

       m α + Σ max(0, 2 h(r_i) − α) ≤ 2π.

   Each wall circle is given an arc of width α and each inner circle an arc of width `2h − α`; the
   rule says these arcs cannot overlap. (For two inner circles this needs `D(r, s) ≥ h(r) + h(s) − α`,
   which holds because `D(r, s) ≥ h(min(r, s))` and `h ≤ α` once the centres are within `q`.)

Two simple facts about the inner circles finish the bound: the j-th closest to the middle is at
distance at least `R(j) − 1`, where `R(j)` is the best radius for j circles, and the two closest have
distances adding up to at least 2.

**Bound.** If n circles fit in radius `1 + b`, then for some number m of wall circles the budget in
fact 3 holds with the inner distances as small as those two facts allow, and the `n − m` inner
circles fit within `q`. `budget_bound.py` finds the smallest `b` for which this is possible.

| n | best known b | bound | bound as % of best | classical area bound as % |
|---|---|---|---|---|
| 2–9 | | equal to the best | 100 | 50–92 |
| 10 | 2.81303 | 2.78453 | 99.0 | 85.4 |
| 11 | 2.92380 | 2.87472 | 98.3 | 87.8 |
| 12 | 3.02960 | 2.96979 | 98.0 | 89.9 |
| 13 | 3.23607 | 3.09127 | 95.5 | 88.8 |
| 14 | 3.32843 | 3.23575 | 97.2 | 90.7 |
| 15 | 3.52136 | 3.35434 | 95.3 | 89.7 |
| 16 | 3.61543 | 3.48503 | 96.4 | 91.1 |
| 17 | 3.79203 | 3.59241 | 94.7 | 90.3 |
| 18 | 3.86370 | 3.72012 | 96.3 | 91.9 |
| 19 | 3.86370 | 3.82130 | 98.9 | 95.1 |
| 20 | 4.12232 | 3.94655 | 95.7 | 92.0 |
| 22 | 4.43972 | 4.19638 | 94.5 | 90.6 |
| 25 | 4.75282 | 4.51861 | 95.1 | 91.5 |
| 30 | 5.19774 | 4.97770 | 95.8 | 93.4 |

The full table is in `budget_bound.txt`. The "classical area bound" is Oler's inequality
`n ≤ 1 + πb/2 + πb²/(2√3)`.

Limits of this table:

- The numbers are computed in ordinary floating point by a simple scan. They are not certified.
- The bound for n uses the best radii for fewer circles. For n up to 22 it needs only 13 or fewer
  circles, which are classical results. For 23 to 30 it also uses 14 to 20 circles, which rest on
  more recent work that we have not checked ourselves.
- For 2 to 9 the bound equals the classical answers. It does not prove anything new there.

## Why it stops being exact at 10

For 2 to 9 circles the best packing is a ring, or a ring with one circle in the middle, and one loop
(the wall) decides everything. From 10 on, the inner circles form loops of their own, and the angle
budget above only looks at the wall loop. Applying the full-turn rule to every loop at once is an
exact test: n circles fit exactly when distances `r_i` and an order round the middle can be chosen so
that no loop demands more than its share of turns. That exact form is what the computer proofs for
15 to 22 circles search through, box by box. So the rule extends to every n, but from 10 on using it
takes a search, not a formula.

## What the known packings look like through this rule

`table.py` and `ring.py` examine the best known packing for each n from 2 to 30.

- **The outer loop is closed.** Going round the wall, each wall circle touches the next, or one
  inner circle touches both. In that case the angle budget is used up exactly:
  `m α + Σ (2h − α) = 2π`. This holds for n = 2–5, 7–20, 22–24, 27 and 30. The exceptions (21, 25, 26,
  28, 29) all have loose circles, and one gap in the outer ring that is bridged by two inner circles
  instead of one. (For 6 our saved packing is the 5 + 1 arrangement; the ring of 6 is equally good.)
- **The wall is not always as full as it could be.** The wall could hold `⌊π / arcsin(1/b)⌋`
  circles. The best known packings for 17, 23, 25 and 28 circles have fewer on the wall than that,
  even counting loose circles. So "fill the wall first" is not a law.
- **Touching pairs.** Counting wall contacts and touching pairs, every packing has at least twice as
  many contacts as circles that are held in place (n = 2 is the one exception), with equality except for
  6, 7, 11, 14, 17, 18 and 19, which have extra contacts.
- **Loops and unknowns.** When the count above is an equality, the number of independent closed
  loops in the contact pattern is one more than the number of inner circles. The unknowns are the
  inner distances and `b`, also one more than the number of inner circles. So the full-turn rule,
  applied with equality to those loops, is a square system that pins down R. For 30 circles that is
  15 unknowns instead of 59 coordinates.

These are observations about the best known packings. They are not proved to hold for best packings
in general.

## Checked in Lean

`Unified.lean`, `Loops.lean` and `Shells.lean` in `lean/CirclePacking/` (Lean 4 with Mathlib, no
`sorry`, standard axioms only):

| theorem | statement |
|---|---|
| `two_le_dist_push` | pushing out (fact 1 for one circle), in any inner-product space |
| `Packable.normalize` | every packing can be rearranged as in fact 1, for every n |
| `wall_count` | circles on the wall satisfy `m · 2 arcsin(1/b) ≤ 2π` (fact 2) |
| `ring_packable`, `ring_centre_packable` | a ring of m circles fits in `1 + 1/sin(π/m)`; so does a ring of m ≥ 6 with one in the middle |
| `packable_iff_ring` | for 2 ≤ n ≤ 6: n circles fit in radius r exactly when `r ≥ 1 + 1/sin(π/n)` |
| `packable_seven_iff` | 7 circles fit exactly when `r ≥ 3` |
| `packable_eight_iff` | 8 circles fit exactly when `r ≥ 1 + 1/sin(π/7)` |
| `angle_budget` | arcs round the middle that do not overlap have half-widths adding up to at most π (the core of fact 3) |
| `packable_nine_iff` | 9 circles fit exactly when `r ≥ 1 + 1/sin(π/8)` |
| `exists_potential` (`Loops.lean`) | inequalities `c(u,v) ≤ x_v − x_u` can be solved when no loop has a positive total |
| `polar_iff` (`Loops.lean`) | two centres are at least 2 apart exactly when their directions differ by at least θ either way round |
| `packable_iff_loops` (`Loops.lean`) | the exact loop test above, for every n |
| `Packable.peel`, `Packable.wrap` (`Shells.lean`) | going in or out by one layer, for every n |

The nine-circle proof follows the bound above: at most 7 circles fit on the wall, at most 2 can be
off it, those 2 are between 0.9 and 1.1 from the middle, and the arcs they block leave no room for 7.

Not yet in Lean: the tight-loop statement, fact 3 in its general form with `h(r)`, and the best
radius for anything from 10 circles on. Ten is
where the inner circles first form a loop of their own, so it needs a case analysis that the
earlier ones do not.

## What is new here, and what is not

Not new:

- The best radii for 2 to 9 circles (Pirl, 1969, and earlier for the smallest cases).
- Pushing out, the wall count and the angle budget. They are used in the computer proofs posted in
  2026 for 15 to 22 circles (see the main README).
- The exact loop test as a piece of mathematics. Those proofs rest on it, and solving difference
  inequalities by looking for positive loops is a standard method. What we add is the formal proof.

Ours, as far as we know:

- The Lean proofs listed above. Until now the Lean files in this repository only proved that
  packings exist; these are the first that prove no smaller radius works. We have not searched for
  earlier formal proofs elsewhere.
- The table of the simple bound for 2 to 30, and the observation that it is exact up to 9.
- The survey of the best known packings (closed outer loop, where the wall is not full).

## Files

- `table.py`: structure of each packing (wall count, inner circles, contacts). Writes `table.json`.
  Finds packings for 2 to 14 circles itself and stores them in `small/`.
- `ring.py`: how the outer loop closes, and how much of the angle budget is used.
- `budget_bound.py`: the bound above. Writes `budget_bound.txt` and `budget_bound.json`.
