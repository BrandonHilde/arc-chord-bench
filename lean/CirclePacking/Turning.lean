import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# Trigonometric inequalities for circles packed against a round wall

* `tilt_le`: `arccos (1 - 2v) - arcsin v ≤ 60°` for `0 ≤ v ≤ 1/2`;
* `wall_inequality`: a lower bound for an area term of an edge of length `ℓ ≥ 2` tilted by `τ ≤ 60°`;
* `half_square_tight`, `epsilon_eq`, `epsilon_gt`: exact identities and a numerical bound for the
  constants `K` and `J`.

These are self-contained statements about real numbers. The bound on the number of circles that uses them is
`turning_bound` in `TurningTheorem.lean`.
-/

namespace CirclePacking.Turning

open Real

/-- The constant `K = (2/3)(2 + √3)`. -/
noncomputable def K : ℝ := 2 / 3 * (2 + √3)

/-- The constant `J = 4(√3 - √2)(√2 - 1)`. -/
noncomputable def J : ℝ := 4 * (√3 - √2) * (√2 - 1)

lemma sqrt3_bounds : 1.732 < √3 ∧ √3 < 1.7321 := by
  constructor
  · rw [lt_sqrt (by norm_num)]; norm_num
  · rw [sqrt_lt' (by norm_num)]; norm_num

lemma sqrt2_bounds : 1.41421 < √2 ∧ √2 < 1.41422 := by
  constructor
  · rw [lt_sqrt (by norm_num)]; norm_num
  · rw [sqrt_lt' (by norm_num)]; norm_num

/-- `arccos (1 - 2v) - arcsin v ≤ 60°` for `0 ≤ v ≤ 1/2`. -/
theorem tilt_le {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1 / 2) :
    arccos (1 - 2 * v) - arcsin v ≤ π / 3 := by
  have hs := sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  obtain ⟨h3, h3'⟩ := sqrt3_bounds
  have ha0 : 0 ≤ arcsin v := arcsin_nonneg.2 h0
  have ha1 : arcsin v ≤ π / 2 := arcsin_le_pi_div_two v
  have key : cos (π / 3 + arcsin v) ≤ 1 - 2 * v := by
    rw [cos_add, cos_pi_div_three, sin_pi_div_three, cos_arcsin, sin_arcsin (by linarith) (by linarith)]
    have hr : √(1 - v ^ 2) ≤ 2 - (4 - √3) * v := by
      rw [sqrt_le_left (by nlinarith)]
      nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h1), mul_nonneg h0 (sub_nonneg.2 h1)]
    linarith
  have := arccos_le_arccos key
  rw [arccos_cos (by positivity) (by linarith [pi_pos])] at this
  linarith

/-- Lower bounds for `sin 2τ` and `cos τ` on `[0, 60°]` by chords, with `m` the distance from `τ` to the
nearer end and `x = 6m/π`. -/
lemma chords {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ π / 3) :
    ∃ x : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ min τ (π / 3 - τ) = π / 6 * x ∧
      x * (3 / 2 - √3 / 2) ≤ sin (2 * τ) + √3 * cos τ - √3 ∧
      √3 / 2 + x / 2 ≤ sin (2 * τ) + √3 / 2 * cos τ := by
  have hp := pi_pos
  have hs := sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  obtain ⟨h3, h3'⟩ := sqrt3_bounds
  rcases le_total τ (π / 6) with h | h
  · obtain ⟨x, hx⟩ : ∃ x, x = 6 * τ / π := ⟨_, rfl⟩
    have hτ : τ = π / 6 * x := by rw [hx]; field_simp
    have x0 : 0 ≤ x := by rw [hx]; positivity
    have x1 : x ≤ 1 := by rw [hx, div_le_one hp]; linarith
    clear hx
    have s := strictConcaveOn_sin_Icc.concaveOn.2 (x := π / 3) (y := 0)
      ⟨by positivity, by linarith⟩ ⟨le_rfl, hp.le⟩ x0 (sub_nonneg.2 x1) (by ring)
    have c := strictConcaveOn_cos_Icc.concaveOn.2 (x := π / 6) (y := 0)
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ x0 (sub_nonneg.2 x1) (by ring)
    simp only [smul_eq_mul, sin_zero, cos_zero, sin_pi_div_three, cos_pi_div_six, mul_zero, add_zero,
      mul_one] at s c
    rw [show x * (π / 3) = 2 * τ by rw [hτ]; ring] at s
    rw [show x * (π / 6) = τ by rw [hτ]; ring] at c
    refine ⟨x, x0, x1, ?_, ?_, ?_⟩
    · rw [min_eq_left (by linarith)]; exact hτ
    · nlinarith [mul_le_mul_of_nonneg_left c (sqrt_nonneg 3)]
    · nlinarith [mul_le_mul_of_nonneg_left c (sqrt_nonneg 3)]
  · obtain ⟨x, hx⟩ : ∃ x, x = 6 * (π / 3 - τ) / π := ⟨_, rfl⟩
    have hτ : π / 3 - τ = π / 6 * x := by rw [hx]; field_simp
    have x0 : 0 ≤ x := by rw [hx]; exact div_nonneg (by linarith) hp.le
    have x1 : x ≤ 1 := by rw [hx, div_le_one hp]; linarith
    clear hx
    have s := strictConcaveOn_sin_Icc.concaveOn.2 (x := π / 3) (y := π - π / 3)
      ⟨by positivity, by linarith⟩ ⟨by linarith, by linarith⟩ x0 (sub_nonneg.2 x1) (by ring)
    have c := strictConcaveOn_cos_Icc.concaveOn.2 (x := π / 6) (y := π / 3)
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ x0 (sub_nonneg.2 x1) (by ring)
    simp only [smul_eq_mul, sin_pi_sub, sin_pi_div_three, cos_pi_div_six, cos_pi_div_three] at s c
    rw [show x * (π / 3) + (1 - x) * (π - π / 3) = 2 * τ by linear_combination (2 : ℝ) * hτ] at s
    rw [show x * (π / 6) + (1 - x) * (π / 3) = τ by linear_combination hτ] at c
    refine ⟨x, x0, x1, ?_, ?_, ?_⟩
    · rw [min_eq_right (by linarith)]; exact hτ
    · nlinarith [mul_le_mul_of_nonneg_left c (sqrt_nonneg 3)]
    · nlinarith [mul_le_mul_of_nonneg_left c (sqrt_nonneg 3)]

/-- The area term of an edge of length `ℓ` and tilt `τ`, less a correction for long edges, is at least a
fixed multiple of `ℓ` times the distance from `τ` to the nearer of `0` and `60°`. -/
theorem wall_inequality {ℓ τ : ℝ} (h2 : 2 ≤ ℓ) (h0 : 0 ≤ τ) (h1 : τ ≤ π / 3) :
    2 / π * ℓ * min τ (π / 3 - τ) ≤
      K * (ℓ * cos τ * (ℓ * sin τ + √3) / 2 - √3 - min (1 / 2) (3 / 4 * max 0 (ℓ - 2 * √2))) := by
  obtain ⟨x, x0, x1, hm, hg, hf⟩ := chords h0 h1
  have hp := pi_pos
  obtain ⟨h3, h3'⟩ := sqrt3_bounds
  obtain ⟨hw, _⟩ := sqrt2_bounds
  have ht : min (1 / 2) (3 / 4 * max 0 (ℓ - 2 * √2)) ≤ 3 / 4 * (ℓ - 2) := by
    refine (min_le_right _ _).trans ?_
    have : max 0 (ℓ - 2 * √2) ≤ ℓ - 2 := max_le (by linarith) (by linarith)
    linarith
  have hsc : 0 ≤ sin τ * cos τ := mul_nonneg (sin_nonneg_of_nonneg_of_le_pi h0 (by linarith))
    (cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩)
  rw [sin_two_mul] at hg hf
  have hΦ : (sin τ * cos τ * 2 + √3 * cos τ - √3) + (ℓ - 2) * (√3 / 2 + x / 2) ≤
      ℓ * cos τ * (ℓ * sin τ + √3) / 2 - √3 := by
    nlinarith [mul_nonneg hsc (sq_nonneg (ℓ - 2)), mul_le_mul_of_nonneg_left hf (sub_nonneg.2 h2)]
  have hK : 2.488 ≤ K := by unfold K; linarith
  have hL : 2 / π * ℓ * min τ (π / 3 - τ) = ℓ * x / 3 := by rw [hm]; field_simp; ring
  have hB : ℓ * x / 6 ≤ ℓ * cos τ * (ℓ * sin τ + √3) / 2 - √3 -
      min (1 / 2) (3 / 4 * max 0 (ℓ - 2 * √2)) := by
    nlinarith [mul_nonneg (sub_nonneg.2 h2) x0]
  have hB0 : 0 ≤ ℓ * x / 6 := by positivity
  rw [hL]
  nlinarith [mul_le_mul hK hB hB0 (by linarith)]

/-- `K` is the reciprocal of `(3/2)(2 - √3)`. -/
theorem half_square_tight : K * (2 - √3) = 2 / 3 := by
  unfold K; nlinarith [sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

/-- Closed form of `J / (2√3 K)`. -/
theorem epsilon_eq : J / (2 * √3 * K) = √3 * (√3 - √2) * (√2 - 1) * (2 - √3) := by
  have h3 := sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hpos : 0 < √3 := by positivity
  have hK : 0 < K := by unfold K; positivity
  rw [div_eq_iff (by positivity)]
  unfold J
  linear_combination (-(2 * √3 ^ 2 * (√3 - √2) * (√2 - 1))) * half_square_tight -
    (4 / 3 * (√3 - √2) * (√2 - 1)) * h3

/-- The value in `epsilon_eq` is more than 0.061. -/
theorem epsilon_gt : 0.061 < √3 * (√3 - √2) * (√2 - 1) * (2 - √3) := by
  have h3 : 1.73205 < √3 ∧ √3 < 1.73206 := by
    constructor
    · rw [lt_sqrt (by norm_num)]; norm_num
    · rw [sqrt_lt' (by norm_num)]; norm_num
  obtain ⟨a, b⟩ := h3
  obtain ⟨c, d⟩ := sqrt2_bounds
  calc (0.061 : ℝ) < 1.73205 * (1.73205 - 1.41422) * (1.41421 - 1) * (2 - 1.73206) := by norm_num
    _ ≤ √3 * (√3 - √2) * (√2 - 1) * (2 - √3) := by
      have e1 : 0 < √3 - √2 := by linarith
      have e2 : 0 < √2 - 1 := by linarith
      have e3 : 0 < 2 - √3 := by linarith
      have m1 : (1.73205 : ℝ) * (1.73205 - 1.41422) ≤ √3 * (√3 - √2) :=
        mul_le_mul a.le (by linarith) (by norm_num) (by positivity)
      have m2 := mul_le_mul m1 (show (1.41421 : ℝ) - 1 ≤ √2 - 1 by linarith) (by norm_num) (by positivity)
      exact mul_le_mul m2 (show (2 : ℝ) - 1.73206 ≤ 2 - √3 by linarith) (by norm_num) (by positivity)

end CirclePacking.Turning
