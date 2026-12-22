import CirclePacking.SphereCurvature
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality

/-!
# The average over all circles of one size

A circle of angular radius `arccos c` around a random direction `m` contains the set `inside X R c m` of points of `X`.

* `curv_inside`: if the points of `X` are dense enough, their total curvature is at most 30 degrees;
* `average_low`, `average_high`: the average of the total curvature, and an upper bound for the average of what the
  faces pay at the circle;
* `total_cost`: together, a lower bound for the total misalignment of the faces.
-/

namespace CirclePacking.Sphere

open Real MeasureTheory Finset Turning

noncomputable section

open Classical in
/-- The points of `X` in the cap around `m`. -/
def inside (X : Finset E) (R c : ℝ) (m : E) : Finset E := X.filter fun x => c * ‖m‖ * R < dot m x

variable {X : Finset E} {R : ℝ}

lemma mem_inside {c : ℝ} {m x : E} : x ∈ inside X R c m ↔ x ∈ X ∧ c * ‖m‖ * R < dot m x := by
  classical
  unfold inside; exact mem_filter

lemma Conf.norm (C : Conf X R) {x : E} (hx : x ∈ X) : ‖x‖ = R := by
  have := C.round x hx
  rw [← norm_sq] at this
  exact (sq_eq_sq₀ (norm_nonneg x) C.R0.le).1 this

lemma Conf.ne (C : Conf X R) {x : E} (hx : x ∈ X) : x ≠ 0 := by
  rintro rfl
  have := C.norm hx
  rw [norm_zero] at this; exact C.R0.ne this

/-- The highest point is close to the direction. -/
lemma top_near (C : Conf X R) (hR : 2 < R) (sat : ∀ p : E, ‖p‖ = R → ∃ x ∈ X, ‖x - p‖ < 2) {v : E} (hv : v ∈ X) {n : E}
    (hn : n ∈ top X v) : n ≠ 0 ∧ InnerProductGeometry.angle n v < arccos (1 - 2 / R ^ 2) := by
  have R0 := C.R0
  have n0 : n ≠ 0 := by
    rintro rfl
    obtain ⟨z, hz, h2⟩ := C.inside (-v) (neg_ne_zero.2 (C.ne hv))
    have hzv : z ≠ v := by
      rintro rfl
      have : dot (-z) z = -dot z z := by simp [dot]; ring
      rw [this, C.round z hz] at h2
      nlinarith [pow_pos C.R0 2]
    have := hn.2 z hz hzv
    simp [dot] at this
  refine ⟨n0, ?_⟩
  have nn : 0 < ‖n‖ := norm_pos_iff.2 n0
  obtain ⟨x, hx, h1⟩ := sat ((R / ‖n‖) • n) (by
    rw [norm_smul, norm_div, norm_norm, Real.norm_of_nonneg R0.le, div_mul_cancel₀ _ nn.ne'])
  have h2 : dot n x ≤ dot n v := by
    by_cases h : x = v
    · rw [h]
    · exact (hn.2 x hx h).le
  have h3 : ‖x - (R / ‖n‖) • n‖ ^ 2 = 2 * R ^ 2 - 2 * (R / ‖n‖) * dot n x := by
    rw [norm_sub_sq_real, norm_smul, norm_div, norm_norm, Real.norm_of_nonneg R0.le, div_mul_cancel₀ _ nn.ne', C.norm hx,
      real_inner_smul_right, inner_eq, dot_comm]
    ring
  have h4 : ‖x - (R / ‖n‖) • n‖ ^ 2 < 4 := by nlinarith [norm_nonneg (x - (R / ‖n‖) • n)]
  rw [h3] at h4
  have h5 : (1 - 2 / R ^ 2) < dot n v / (‖n‖ * ‖v‖) := by
    rw [C.norm hv, lt_div_iff₀ (by positivity)]
    have h6 : R / ‖n‖ * dot n x ≤ R / ‖n‖ * dot n v := mul_le_mul_of_nonneg_left h2 (by positivity)
    have h7 : R ^ 2 - 2 < R / ‖n‖ * dot n v := by linarith
    have h8 := mul_lt_mul_of_pos_right h7 (by positivity : 0 < ‖n‖ / R)
    have e1 : R / ‖n‖ * dot n v * (‖n‖ / R) = dot n v := by field_simp
    have e2 : (R ^ 2 - 2) * (‖n‖ / R) = (1 - 2 / R ^ 2) * (‖n‖ * R) := by field_simp
    rwa [e1, e2] at h8
  unfold InnerProductGeometry.angle
  rw [inner_eq]
  refine arccos_lt_arccos ?_ h5 ?_
  · have : 2 / R ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
    linarith
  · rw [← inner_eq]; exact (abs_le.1 (abs_real_inner_div_norm_mul_norm_le_one n v)).2

/-- The curvature inside a circle of angular radius `ρ` is at most 30 degrees. -/
lemma curv_inside (C : Conf X R) (hR : 2 < R) (sat : ∀ p : E, ‖p‖ = R → ∃ x ∈ X, ‖x - p‖ < 2) {ρ : ℝ} (ρ0 : 0 ≤ ρ)
    (hρ : ρ + arccos (1 - 2 / R ^ 2) ≤ arccos (11 / 12)) {m : E} (hm : m ≠ 0) :
    ∑ v ∈ inside X R (cos ρ) m, curv X v ≤ π / 6 := by
  have hp := pi_pos
  have mm : 0 < ‖m‖ := norm_pos_iff.2 hm
  have sub : inside X R (cos ρ) m ⊆ X := fun x hx => (mem_inside.1 hx).1
  have e0 := arccos_nonneg (1 - 2 / R ^ 2)
  have a1 : arccos (11 / 12) ≤ π / 2 := arccos_le_pi_div_two.2 (by norm_num)
  obtain ⟨D, hD⟩ : ∃ D : Set E, D = {n : E | ‖n‖ < 1 ∧ 11 / 12 * ‖n‖ * ‖m‖ < inner ℝ n m} := ⟨_, rfl⟩
  have vD : volume D = ENNReal.ofReal (2 * π / 3 * (1 - 11 / 12)) := by
    rw [hD]; exact cap_vol hm (by norm_num) (by norm_num)
  have h := top_sum_le (X := X) sub (D := D) (fun v hv n hn => by
    obtain ⟨hvX, hvm⟩ := mem_inside.1 hv
    obtain ⟨n0, h1⟩ := top_near C hR sat hvX hn
    have nn : 0 < ‖n‖ := norm_pos_iff.2 n0
    have h2 : InnerProductGeometry.angle v m < ρ := by
      rw [InnerProductGeometry.angle_comm]
      have h3 : cos ρ < cos (InnerProductGeometry.angle m v) := by
        rw [InnerProductGeometry.cos_angle, lt_div_iff₀ (by rw [C.norm hvX]; exact mul_pos mm C.R0), inner_eq, C.norm hvX]
        linarith
      by_contra hh
      push Not at hh
      exact absurd (cos_le_cos_of_nonneg_of_le_pi ρ0 (InnerProductGeometry.angle_le_pi _ _) hh) (not_le.2 h3)
    have h3 := InnerProductGeometry.angle_le_angle_add_angle n v m
    have h4 : InnerProductGeometry.angle n m < arccos (11 / 12) := by linarith
    have h5 : 11 / 12 < cos (InnerProductGeometry.angle n m) := by
      rw [← cos_arccos (by norm_num : (-1 : ℝ) ≤ 11 / 12) (by norm_num)]
      exact cos_lt_cos_of_nonneg_of_le_pi (InnerProductGeometry.angle_nonneg _ _) (by linarith) h4
    rw [InnerProductGeometry.cos_angle, lt_div_iff₀ (mul_pos nn mm)] at h5
    rw [hD]; exact ⟨hn.1, by rw [mul_assoc]; exact h5⟩) (by rw [vD]; exact ENNReal.ofReal_ne_top)
  rw [measureReal_def, vD, ENNReal.toReal_ofReal (by positivity)] at h
  rw [sum_congr rfl fun v hv => curv_eq C (sub hv), ← mul_sum]
  linarith

lemma curv_nonneg (C : Conf X R) {v : E} (hv : v ∈ X) : 0 ≤ curv X v := by
  rw [curv_eq C hv]; exact mul_nonneg (by norm_num) measureReal_nonneg

/-! ### Averages -/

/-- Directions `m` for which the circle contains `x`. -/
def capOf (R c : ℝ) (x : E) : Set E := {m | ‖m‖ < 1 ∧ c * ‖m‖ * R < dot m x}

lemma capOf_meas (R c : ℝ) (x : E) : MeasurableSet (capOf R c x) :=
  meas_norm.inter (measurableSet_lt (by fun_prop) (dot_cont x).measurable)

lemma capOf_fin (R c : ℝ) (x : E) : volume (capOf R c x) ≠ ⊤ := ball_fin fun _ hn => hn.1

lemma capOf_vol (C : Conf X R) {c : ℝ} (c0 : 0 ≤ c) (c1 : c < 1) {x : E} (hx : x ∈ X) :
    volume.real (capOf R c x) = 2 * π / 3 * (1 - c) := by
  have := cap_vol (C.ne hx) c0 c1
  simp only [inner_eq, C.norm hx] at this
  rw [measureReal_def]; unfold capOf
  rw [this, ENNReal.toReal_ofReal (by have := pi_pos; have : 0 ≤ 1 - c := by linarith
                                      positivity)]

/-- Directions for which the circle separates `x` and `y`. -/
def sepOf (R c : ℝ) (x y : E) : ℝ := volume.real (capOf R c x \ capOf R c y) + volume.real (capOf R c y \ capOf R c x)

lemma sepOf_comm (R c : ℝ) (x y : E) : sepOf R c x y = sepOf R c y x := by unfold sepOf; ring

lemma sep_le (C : Conf X R) {c s : ℝ} (c0 : 0 ≤ c) (s0 : 0 < s) (h : c ^ 2 + s ^ 2 = 1) {x y : E} (hx : x ∈ X) (hy : y ∈ X) :
    sepOf R c x y ≤ 4 * s / 3 * InnerProductGeometry.angle x y := by
  have key : ∀ x ∈ X, ∀ y ∈ X, volume.real (capOf R c x \ capOf R c y) ≤ 2 * s / 3 * InnerProductGeometry.angle x y := by
    intro x hx y hy
    have h1 := separate_vol (C.ne hx) (C.ne hy) c0 s0 h
    simp only [inner_eq, C.norm hx, C.norm hy] at h1
    refine ENNReal.toReal_le_of_le_ofReal (by have := InnerProductGeometry.angle_nonneg x y; positivity) (le_trans (measure_mono ?_) h1)
    rintro m ⟨⟨h2, h3⟩, h4⟩
    exact ⟨h2, h3, not_lt.1 fun h => h4 ⟨h2, h⟩⟩
  have k1 := key x hx y hy
  have k2 := key y hy x hx
  rw [InnerProductGeometry.angle_comm y x] at k2
  unfold sepOf; linarith

end

end CirclePacking.Sphere
