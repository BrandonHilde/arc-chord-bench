import CirclePacking.Turning
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The turning constant `J` (section 7 of `turning/PROOF.md`)

`d6 x` is the distance from the angle `x` to the nearest multiple of 60 degrees. A line at distance `b sin φ`
from the middle meets a round wall at two places whose directions differ by `2φ` up to a half turn.
`turning_constant` computes the average of `d6 (2φ)` over all lines.
-/

namespace CirclePacking.Turning

open Real intervalIntegral

/-- Distance to the nearest multiple of `π/3`. -/
noncomputable def d6 (x : ℝ) : ℝ := π / 3 * |x / (π / 3) - round (x / (π / 3))|

lemma d6_up {x : ℝ} (j : ℤ) (h : j * (π / 3) ≤ x) (h' : x ≤ j * (π / 3) + π / 6) :
    d6 x = x - j * (π / 3) := by
  have hp := pi_pos
  have h1 : (j : ℝ) ≤ x / (π / 3) := by rw [le_div_iff₀ (by positivity)]; exact h
  have h2 : x / (π / 3) ≤ j + 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith
  have h3 : Int.fract (x / (π / 3)) = x / (π / 3) - j :=
    Int.fract_eq_iff.2 ⟨by linarith, by linarith, j, by ring⟩
  rw [d6, abs_sub_round_eq_min, h3, min_eq_left (by linarith)]
  field_simp

lemma d6_down {x : ℝ} (j : ℤ) (h : j * (π / 3) + π / 6 ≤ x) (h' : x ≤ (j + 1) * (π / 3)) :
    d6 x = (j + 1) * (π / 3) - x := by
  have hp := pi_pos
  rcases h'.eq_or_lt with e | h'
  · have := d6_up (x := x) (j + 1) (by push_cast; linarith) (by push_cast; linarith)
    rw [this, e]; push_cast; ring
  · have h1 : (j : ℝ) + 1 / 2 ≤ x / (π / 3) := by rw [le_div_iff₀ (by positivity)]; linarith
    have h2 : x / (π / 3) < j + 1 := by rw [div_lt_iff₀ (by positivity)]; exact h'
    have h3 : Int.fract (x / (π / 3)) = x / (π / 3) - j :=
      Int.fract_eq_iff.2 ⟨by linarith, by linarith, j, by ring⟩
    rw [d6, abs_sub_round_eq_min, h3, min_eq_right (by linarith)]
    field_simp; ring

/-- One tooth of the zigzag. -/
lemma tooth (j : ℤ) {u : ℝ} (hu : u = j * (π / 6)) :
    IntervalIntegrable (fun x => d6 (2 * x) * cos x) MeasureTheory.volume u (u + π / 6) ∧
      ∫ x in u..(u + π / 6), d6 (2 * x) * cos x =
        4 * cos (u + π / 12) - 2 * cos u - 2 * cos (u + π / 6) := by
  have hp := pi_pos
  have e1 : ∀ x ∈ Set.uIcc u (u + π / 12), d6 (2 * x) * cos x = (2 * x - 2 * u) * cos x := by
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    rw [d6_up j (by linarith [hx.1]) (by linarith [hx.2])]; congr 1; rw [hu]; ring
  have e2 : ∀ x ∈ Set.uIcc (u + π / 12) (u + π / 6),
      d6 (2 * x) * cos x = (2 * (u + π / 6) - 2 * x) * cos x := by
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    rw [d6_down j (by linarith [hx.1]) (by linarith [hx.2])]; congr 1; rw [hu]; ring
  have i1 : IntervalIntegrable (fun x => (2 * x - 2 * u) * cos x) MeasureTheory.volume u (u + π / 12) :=
    (by fun_prop : Continuous fun x : ℝ => (2 * x - 2 * u) * cos x).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun x => (2 * (u + π / 6) - 2 * x) * cos x) MeasureTheory.volume
      (u + π / 12) (u + π / 6) :=
    (by fun_prop : Continuous fun x : ℝ => (2 * (u + π / 6) - 2 * x) * cos x).intervalIntegrable _ _
  have f1 : ∫ x in u..(u + π / 12), (2 * x - 2 * u) * cos x =
      π / 6 * sin (u + π / 12) + 2 * cos (u + π / 12) - 2 * cos u := by
    rw [integral_eq_sub_of_hasDerivAt (f := fun x => (2 * x - 2 * u) * sin x + 2 * cos x)
      (fun x _ => ?_) i1]
    · ring
    · have := ((((hasDerivAt_id x).const_mul 2).sub_const (2 * u)).mul (hasDerivAt_sin x)).add
        ((hasDerivAt_cos x).const_mul 2)
      refine this.congr_deriv ?_
      simp only [id]; ring
  have f2 : ∫ x in (u + π / 12)..(u + π / 6), (2 * (u + π / 6) - 2 * x) * cos x =
      -2 * cos (u + π / 6) - π / 6 * sin (u + π / 12) + 2 * cos (u + π / 12) := by
    rw [integral_eq_sub_of_hasDerivAt
      (f := fun x => (2 * (u + π / 6) - 2 * x) * sin x - 2 * cos x) (fun x _ => ?_) i2]
    · ring
    · have := ((((hasDerivAt_id x).const_mul 2).const_sub (2 * (u + π / 6))).mul
        (hasDerivAt_sin x)).sub ((hasDerivAt_cos x).const_mul 2)
      refine this.congr_deriv ?_
      simp only [id]; ring
  have k1 : IntervalIntegrable (fun x => d6 (2 * x) * cos x) MeasureTheory.volume u (u + π / 12) :=
    i1.congr (fun x hx => (e1 x (Set.uIoc_subset_uIcc hx)).symm)
  have k2 : IntervalIntegrable (fun x => d6 (2 * x) * cos x) MeasureTheory.volume (u + π / 12)
      (u + π / 6) := i2.congr (fun x hx => (e2 x (Set.uIoc_subset_uIcc hx)).symm)
  refine ⟨k1.trans k2, ?_⟩
  rw [← integral_add_adjacent_intervals k1 k2, integral_congr e1, integral_congr e2, f1, f2]
  ring

/-- The turning constant: `2 ∫ d6 (2φ) cos φ` over `[0, π/2]` is `4 (√3 - √2) (√2 - 1)`. -/
theorem turning_constant : 2 * ∫ x in (0 : ℝ)..(π / 2), d6 (2 * x) * cos x = J := by
  obtain ⟨i0, h0⟩ := tooth 0 (u := 0) (by simp)
  obtain ⟨i1, h1⟩ := tooth 1 (u := π / 6) (by simp)
  obtain ⟨i2, h2⟩ := tooth 2 (u := π / 3) (by push_cast; ring)
  rw [show (0 : ℝ) + π / 6 = π / 6 by ring] at i0 h0
  rw [show π / 6 + π / 6 = π / 3 by ring] at i1 h1
  rw [show π / 3 + π / 6 = π / 2 by ring] at i2 h2
  rw [← integral_add_adjacent_intervals (i0.trans i1) i2, ← integral_add_adjacent_intervals i0 i1,
    h0, h1, h2]
  have c1 : cos (0 + π / 12) + cos (π / 3 + π / 12) = √2 * √3 / 2 := by
    rw [cos_add_cos, show (0 + π / 12 + (π / 3 + π / 12)) / 2 = π / 4 by ring,
      show (0 + π / 12 - (π / 3 + π / 12)) / 2 = -(π / 6) by ring, cos_neg, cos_pi_div_four,
      cos_pi_div_six]
    ring
  rw [show π / 6 + π / 12 = π / 4 by ring, cos_zero, cos_pi_div_four, cos_pi_div_six,
    cos_pi_div_three, cos_pi_div_two]
  have w := sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  unfold J
  linear_combination 8 * c1 + 4 * w

end CirclePacking.Turning
