import CirclePacking.SphereMean
import CirclePacking.SphereArea

/-!
# The bound for points in general position

`bound R = 2 π / √3 R² - c R + 12` with `c = 3 π (2 - √3) / √69`.

* `card_four`: at most `4 R²` points, by disjoint caps; enough for small spheres;
* `Conf.bound`: the bound for points in general position that leave no room for a further point.
-/

namespace CirclePacking.Sphere

open Real Finset MeasureTheory Turning

noncomputable section

variable {X : Finset E} {R : ℝ}

/-- The gain for each unit of the radius. -/
def gain : ℝ := 3 * π * (2 - √3) / √69

def bound (R : ℝ) : ℝ := 2 * π / √3 * R ^ 2 - gain * R + 12

lemma sqrt3_bounds : 1.73205 < √3 ∧ √3 < 1.73206 :=
  ⟨lt_sqrt_of_sq_lt (by norm_num), (sqrt_lt' (by norm_num)).2 (by norm_num)⟩

lemma sqrt23_bounds : 4.7958 < √23 ∧ √23 < 4.7959 :=
  ⟨lt_sqrt_of_sq_lt (by norm_num), (sqrt_lt' (by norm_num)).2 (by norm_num)⟩

lemma lead_bounds : 3.627 < 2 * π / √3 ∧ 2 * π / √3 < 3.6277 := by
  have h1 := pi_gt_d4
  have h2 := pi_lt_d4
  obtain ⟨h3, h4⟩ := sqrt3_bounds
  constructor
  · rw [lt_div_iff₀ (by linarith)]; nlinarith
  · rw [div_lt_iff₀ (by linarith)]; nlinarith

lemma gain_eq : 2 * π / (√3 * K) / √23 = gain := by
  have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have h0 : 0 < √3 := by positivity
  have h23 : 0 < √23 := by positivity
  have e : √69 = √3 * √23 := by rw [← sqrt_mul (by norm_num)]; norm_num
  unfold gain K
  rw [e]
  field_simp
  linear_combination h3

lemma gain_bounds : 0.303 < gain ∧ gain < 0.305 := by
  have h1 := pi_gt_d4
  have h2 := pi_lt_d4
  obtain ⟨h3, h4⟩ := sqrt3_bounds
  have h5 : 8.306 < √69 := lt_sqrt_of_sq_lt (by norm_num)
  have h6 : √69 < 8.307 := (sqrt_lt' (by norm_num)).2 (by norm_num)
  unfold gain
  constructor
  · rw [lt_div_iff₀ (by linarith)]; nlinarith
  · rw [div_lt_iff₀ (by linarith)]; nlinarith

/-- `bound` is increasing where it is used. -/
lemma bound_mono {R R' : ℝ} (h1 : 1 ≤ R) (h : R ≤ R') : bound R ≤ bound R' := by
  obtain ⟨a, _⟩ := lead_bounds
  obtain ⟨_, b⟩ := gain_bounds
  have e : bound R' - bound R = (R' - R) * (2 * π / √3 * (R' + R) - gain) := by unfold bound; ring
  have : 0 ≤ (R' - R) * (2 * π / √3 * (R' + R) - gain) := mul_nonneg (by linarith) (by nlinarith)
  linarith

/-! ### Small spheres -/

/-- At most `4 R²` points. -/
lemma card_four (hR : 1 ≤ R) (on : ∀ x ∈ X, ‖x‖ = R) (sep : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → 2 ≤ ‖x - y‖) :
    (X.card : ℝ) ≤ 4 * R ^ 2 := by
  have R0 : 0 < R := by linarith
  have hp := pi_pos
  obtain ⟨c, hc⟩ : ∃ c, c = √(1 - 1 / R ^ 2) := ⟨_, rfl⟩
  have i0 : 1 / R ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
  have i1 : 0 < 1 / R ^ 2 := by positivity
  have c0 : 0 ≤ c := by rw [hc]; positivity
  have c2 : c ^ 2 = 1 - 1 / R ^ 2 := by rw [hc, sq_sqrt (by linarith)]
  have c1 : c < 1 := by nlinarith
  obtain ⟨V, hV⟩ : ∃ V : E → Set E, V = fun x => {n | ‖n‖ < 1 ∧ c * ‖n‖ * R < inner ℝ n x} := ⟨_, rfl⟩
  have vol : ∀ x ∈ X, volume.real (V x) = 2 * π / 3 * (1 - c) := by
    intro x hx
    have h := cap_vol (e := x) (norm_pos_iff.1 (by rw [on x hx]; exact R0)) c0 c1
    rw [on x hx] at h
    rw [measureReal_def, hV]
    simp only
    rw [h, ENNReal.toReal_ofReal (mul_nonneg (by positivity) (by linarith))]
  have meas : ∀ x, MeasurableSet (V x) := by
    intro x
    have h1 : Measurable fun n : E => c * ‖n‖ * R := by fun_prop
    have h2 : Measurable fun n : E => (inner ℝ n x : ℝ) := by fun_prop
    rw [hV]; exact meas_norm.inter (measurableSet_lt h1 h2)
  have disj : (X : Set E).PairwiseDisjoint V := by
    intro x hx y hy hxy
    rw [Function.onFun, Set.disjoint_left, hV]
    rintro n ⟨_, h1⟩ ⟨_, h2⟩
    have h3 : 2 * (c * ‖n‖ * R) < inner ℝ n (x + y) := by rw [inner_add_right]; linarith
    have h4 := real_inner_le_norm n (x + y)
    have h5 : ‖x + y‖ ≤ 2 * c * R := by
      refine le_of_sq_le_sq ?_ (by positivity)
      have p := parallelogram_law_with_norm ℝ x y
      rw [on x hx, on y hy] at p
      have s := sep x hx y hy hxy
      have e : (2 * c * R) ^ 2 = 4 * R ^ 2 - 4 := by rw [mul_pow, mul_pow, c2]; field_simp; ring
      rw [e]; nlinarith
    have h6 := mul_le_mul_of_nonneg_left h5 (norm_nonneg n)
    linarith
  have h := measureReal_biUnion_finset (μ := volume) disj (fun x _ => meas x) (fun x _ => ball_fin fun n hn => by
    rw [hV] at hn; exact hn.1)
  rw [sum_congr rfl vol, sum_const, nsmul_eq_mul] at h
  have le : volume.real (⋃ x ∈ X, V x) ≤ 4 * π / 3 := by
    rw [← ball_real]
    refine measureReal_mono (Set.iUnion₂_subset fun x _ n hn => ?_) measure_ball_lt_top.ne
    rw [hV] at hn; exact mem_ball_zero_iff.2 hn.1
  rw [h] at le
  have half : 1 / (2 * R ^ 2) ≤ 1 - c := by
    have : 1 / R ^ 2 = 2 * (1 / (2 * R ^ 2)) := by field_simp
    nlinarith
  have n0 : (0 : ℝ) ≤ X.card := by positivity
  have h7 : (X.card : ℝ) * (1 - c) ≤ 2 := by
    have : 2 * π / 3 * (X.card * (1 - c)) ≤ 2 * π / 3 * 2 := by linarith
    exact le_of_mul_le_mul_left this (by positivity)
  have h8 := (mul_le_mul_of_nonneg_left half n0).trans h7
  rw [mul_one_div, div_le_iff₀ (by positivity)] at h8
  linarith

/-! ### Large spheres -/

/-- The angle between two neighbours, by their distance. -/
lemma angle_le (C : Conf X R) (hR : 2 < R) {y w : E} (hy : y ∈ X) (hw : w ∈ X) (h : ‖w - y‖ < 4) :
    InnerProductGeometry.angle y w ≤ 1 / √(R ^ 2 - 4) * ‖w - y‖ := by
  have R0 := C.R0
  have hp := pi_pos
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = InnerProductGeometry.angle y w := ⟨_, rfl⟩
  have t0 : 0 ≤ θ := by rw [hθ]; exact InnerProductGeometry.angle_nonneg _ _
  have t1 : θ ≤ π := by rw [hθ]; exact InnerProductGeometry.angle_le_pi _ _
  have s0 : 0 ≤ sin (θ / 2) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have q0 : 0 < R ^ 2 - 4 := by nlinarith
  have e1 : ‖w - y‖ = 2 * R * sin (θ / 2) := by
    refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    have h1 := InnerProductGeometry.cos_angle_mul_norm_mul_norm y w
    rw [← hθ, C.norm hy, C.norm hw] at h1
    have h2 : cos θ = 1 - 2 * sin (θ / 2) ^ 2 := by
      have := cos_two_mul (θ / 2)
      rw [mul_div_cancel₀ _ (two_ne_zero)] at this
      rw [this]; have := sin_sq_add_cos_sq (θ / 2); linarith
    rw [norm_sub_sq_real, C.norm hy, C.norm hw, real_inner_comm, ← h1, h2]; ring
  have s1 : R * sin (θ / 2) < 2 := by rw [e1] at h; linarith
  have c0 : 0 ≤ cos (θ / 2) := cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have c1 : √(R ^ 2 - 4) ≤ R * cos (θ / 2) := by
    refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have := sin_sq_add_cos_sq (θ / 2)
    have h3 : (R * sin (θ / 2)) ^ 2 ≤ 4 := by nlinarith [mul_nonneg R0.le s0]
    have h4 : (R * sin (θ / 2)) ^ 2 + (R * cos (θ / 2)) ^ 2 = R ^ 2 := by rw [mul_pow, mul_pow, ← mul_add, this, mul_one]
    linarith
  have r0 : 0 < √(R ^ 2 - 4) := sqrt_pos.2 q0
  have c2 : 0 < cos (θ / 2) := by
    by_contra hh
    have : cos (θ / 2) = 0 := le_antisymm (not_lt.1 hh) c0
    rw [this, mul_zero] at c1; linarith
  have lt : θ / 2 < π / 2 := by
    by_contra hh
    push Not at hh
    exact absurd c2 (not_lt.2 (cos_nonpos_of_pi_div_two_le_of_le hh (by linarith)))
  have h5 : θ / 2 * cos (θ / 2) ≤ sin (θ / 2) := by
    have := le_tan (by linarith : 0 ≤ θ / 2) lt
    rwa [tan_eq_sin_div_cos, le_div_iff₀ c2] at this
  rw [← hθ, e1, one_div, inv_mul_eq_div, le_div_iff₀ r0]
  have h6 := mul_le_mul_of_nonneg_left c1 t0
  nlinarith

/-- The area part, with `F = 6 N - 12`. -/
lemma area_half (C : Conf X R) (hR : 2 < R) (sat : ∀ p : E, ‖p‖ = R → ∃ x ∈ X, ‖x - p‖ < 2) :
    ∑ f ∈ flags X, ‖nor f.1 f.2.1 f.2.2‖ / 2 ≤ 12 * π * (R ^ 2 + 2 + 4 / (R ^ 2 - 2)) := by
  have R0 := C.R0
  have h := area_sum C hR sat
  have q0 : 0 < R ^ 2 - 2 := by nlinarith
  have e : R - 2 / R = (R ^ 2 - 2) / R := by field_simp
  rw [e, div_mul_eq_mul_div, div_le_iff₀ R0] at h
  have e2 : 12 * π * (R ^ 2 + 2 + 4 / (R ^ 2 - 2)) = 12 * π * R ^ 4 / (R ^ 2 - 2) := by field_simp; ring
  rw [← sum_div, e2, le_div_iff₀ q0]
  linarith

theorem core (C : Conf X R) (hR : 2 < R) (sat : ∀ p : E, ‖p‖ = R → ∃ x ∈ X, ‖x - p‖ < 2)
    (sep : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → 2 ≤ ‖x - y‖) {ρ : ℝ} (ρ0 : 0 < ρ)
    (hρ : ρ + arccos (1 - 2 / R ^ 2) ≤ arccos (11 / 12)) :
    12 * π / K * (tan (ρ / 2) * √(R ^ 2 - 4)) + √3 * (6 * X.card - 12) ≤ 12 * π * (R ^ 2 + 2 + 4 / (R ^ 2 - 2)) := by
  have hp := pi_pos
  have K0 : 0 < K := by unfold K; positivity
  have a1 : arccos (11 / 12) ≤ π / 2 := arccos_le_pi_div_two.2 (by norm_num)
  have e0 := arccos_nonneg (1 - 2 / R ^ 2)
  have r0 : 0 < √(R ^ 2 - 4) := sqrt_pos.2 (by nlinarith)
  have h := total_cost C hR sat ρ0 hρ (β := 1 / √(R ^ 2 - 4)) fun x y w hF => by
    obtain ⟨D, D0, D4, h1, _⟩ := hF.sines C hR sat
    refine angle_le C hR hF.hy hF.hw ?_
    rw [h1]
    nlinarith [sin_le_one (ang x y w)]
  have h2 := cost_le C hR sat sep
  have h3 := area_half C hR sat
  rw [card_flags C] at h2
  have s0 : 0 < sin (ρ / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have c0 : 0 < cos (ρ / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have e1 : 1 - cos ρ = 2 * sin (ρ / 2) ^ 2 := by
    have := cos_two_mul (ρ / 2)
    rw [mul_div_cancel₀ _ (two_ne_zero)] at this
    rw [this]; have := sin_sq_add_cos_sq (ρ / 2); linarith
  have e2 : sin ρ = 2 * sin (ρ / 2) * cos (ρ / 2) := by
    have := sin_two_mul (ρ / 2)
    rwa [mul_div_cancel₀ _ (two_ne_zero)] at this
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ f ∈ flags X, (‖f.1 - f.2.2‖ + ‖f.2.1 - f.1‖ - ‖f.2.2 - f.2.1‖) * d6 (ang f.1 f.2.1 f.2.2) :=
    ⟨_, rfl⟩
  rw [← hS] at h h2
  have h4 : 4 * π ^ 2 * (tan (ρ / 2) * √(R ^ 2 - 4)) ≤ S := by
    rw [tan_eq_sin_div_cos]
    rw [e1, e2] at h
    have : 4 * π ^ 2 * (sin (ρ / 2) / cos (ρ / 2) * √(R ^ 2 - 4)) =
        4 * π ^ 2 * (2 * sin (ρ / 2) ^ 2) / (2 * sin (ρ / 2) * cos (ρ / 2) * (1 / √(R ^ 2 - 4))) := by field_simp
    rw [this, div_le_iff₀ (by positivity)]
    linarith
  have h5 := h4.trans h2
  obtain ⟨T, hT⟩ : ∃ T, T = tan (ρ / 2) * √(R ^ 2 - 4) := ⟨_, rfl⟩
  rw [← hT] at h5 ⊢
  have h6 : 12 * π / K * T ≤ ∑ f ∈ flags X, ‖nor f.1 f.2.1 f.2.2‖ / 2 - √3 * (6 * X.card - 12) := by
    have e3 : 12 * π / K * T = 4 * π ^ 2 * T / (π * K / 3) := by field_simp; ring
    rw [e3, div_le_iff₀ (by positivity)]
    linarith
  linarith

/-- The same without the misalignment. -/
theorem core_plain (C : Conf X R) (hR : 2 < R) (sat : ∀ p : E, ‖p‖ = R → ∃ x ∈ X, ‖x - p‖ < 2)
    (sep : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → 2 ≤ ‖x - y‖) :
    √3 * (6 * X.card - 12) ≤ 12 * π * (R ^ 2 + 2 + 4 / (R ^ 2 - 2)) := by
  have hp := pi_pos
  have K0 : 0 < K := by unfold K; positivity
  have h2 := cost_le C hR sat sep
  have h3 := area_half C hR sat
  rw [card_flags C] at h2
  have h1 : 0 ≤ ∑ f ∈ flags X, (‖f.1 - f.2.2‖ + ‖f.2.1 - f.1‖ - ‖f.2.2 - f.2.1‖) * d6 (ang f.1 f.2.1 f.2.2) := by
    refine sum_nonneg fun f _ => mul_nonneg ?_ (d6_nonneg _)
    have := norm_sub_le_norm_sub_add_norm_sub f.2.2 f.1 f.2.1
    rw [norm_sub_rev f.2.2 f.1, norm_sub_rev f.1 f.2.1] at this; linarith
  have h4 := h1.trans h2
  have h5 := (mul_nonneg_iff_of_pos_left (by positivity : 0 < π * K / 3)).1 h4
  linarith

/-- The size of the circles, for `R ≥ 8`. -/
lemma circle_size (hR : 8 ≤ R) : ∃ ρ : ℝ, 0 < ρ ∧ ρ + arccos (1 - 2 / R ^ 2) ≤ arccos (11 / 12) ∧
    R / √23 - 1.12 ≤ tan (ρ / 2) * √(R ^ 2 - 4) := by
  have R0 : 0 < R := by linarith
  have hp := pi_gt_three
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = 1.01 / R := ⟨_, rfl⟩
  have d0 : 0 < δ := by rw [hδ]; positivity
  have d1 : δ ≤ 0.12625 := by rw [hδ, div_le_iff₀ R0]; linarith
  have dR : δ * R = 1.01 := by rw [hδ]; field_simp
  have i2 : 2 / R ^ 2 = 2 / 1.0201 * δ ^ 2 := by rw [hδ]; field_simp; norm_num
  -- the angular distance to the nearest point
  have h1 : arccos (1 - 2 / R ^ 2) ≤ 2 * δ := by
    rw [← arccos_cos (by linarith : 0 ≤ 2 * δ) (by linarith)]
    refine arccos_le_arccos ?_
    have := cos_bound (x := 2 * δ) (by rw [abs_of_pos (by linarith)]; linarith)
    rw [abs_of_pos (by linarith : 0 < 2 * δ)] at this
    have := (abs_le.1 this).2
    rw [i2]
    have q1 : δ ^ 2 ≤ 0.016 := by nlinarith
    have q2 : δ ^ 4 ≤ 0.016 * δ ^ 2 := by nlinarith [sq_nonneg δ]
    have q3 : 0 < δ ^ 2 := by positivity
    norm_num at q2 ⊢
    nlinarith
  obtain ⟨α, hα⟩ : ∃ α, α = arccos (11 / 12) := ⟨_, rfl⟩
  have a1 : α ≤ π / 2 := by rw [hα]; exact arccos_le_pi_div_two.2 (by norm_num)
  have ca : cos α = 11 / 12 := by rw [hα]; exact cos_arccos (by norm_num) (by norm_num)
  have a0 : 2 * δ < α := by
    by_contra hh
    push Not at hh
    have := cos_le_cos_of_nonneg_of_le_pi (by rw [hα]; exact arccos_nonneg _) (by linarith) hh
    have := one_sub_sq_div_two_le_cos (x := 2 * δ)
    nlinarith
  have a2 : 0 < α := by linarith
  have c0 : 0 < cos (α / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have s0 : 0 < sin (α / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have c2 : cos (α / 2) ^ 2 = 23 / 24 := by
    have := cos_two_mul (α / 2)
    rw [mul_div_cancel₀ _ (two_ne_zero), ca] at this; linarith
  have s2 : sin (α / 2) ^ 2 = 1 / 24 := by have := sin_sq_add_cos_sq (α / 2); linarith
  have r23 : √23 ^ 2 = 23 := sq_sqrt (by norm_num)
  have r0 : 0 < √23 := by positivity
  have ta : sin (α / 2) * √23 = cos (α / 2) := by
    refine (sq_eq_sq₀ (by positivity) c0.le).1 ?_
    rw [mul_pow, r23, s2, c2]; norm_num
  refine ⟨α - 2 * δ, by linarith, by rw [← hα]; linarith, ?_⟩
  have e : (α - 2 * δ) / 2 = α / 2 - δ := by ring
  rw [e]
  have cb : 0 < cos (α / 2 - δ) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have cle : cos (α / 2) ≤ cos (α / 2 - δ) := cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  -- `tan` is convex
  have t1 : 1 / √23 - 24 / 23 * δ ≤ tan (α / 2 - δ) := by
    have h2 : 1 / √23 = sin (α / 2) / cos (α / 2) := by rw [← ta]; field_simp
    have h3 : sin (α / 2) / cos (α / 2) - tan (α / 2 - δ) = sin δ / (cos (α / 2) * cos (α / 2 - δ)) := by
      rw [tan_eq_sin_div_cos]
      have : sin δ = sin (α / 2) * cos (α / 2 - δ) - cos (α / 2) * sin (α / 2 - δ) := by
        rw [← sin_sub]; congr 1; ring
      rw [this, div_sub_div _ _ c0.ne' cb.ne']
    have h4 : sin δ / (cos (α / 2) * cos (α / 2 - δ)) ≤ 24 / 23 * δ := by
      rw [div_le_iff₀ (by positivity)]
      have h5 := sin_le d0.le
      have h6 : 23 / 24 ≤ cos (α / 2) * cos (α / 2 - δ) := by rw [← c2, sq]; exact mul_le_mul_of_nonneg_left cle c0.le
      nlinarith
    rw [h2]; linarith
  have q1 : R - 2.1 / R ≤ √(R ^ 2 - 4) := by
    refine le_sqrt_of_sq_le ?_
    have e1 : (R - 2.1 / R) ^ 2 = R ^ 2 - 4.2 + 4.41 / R ^ 2 := by field_simp; ring
    have e2 : 4.41 / R ^ 2 ≤ 0.2 := by rw [div_le_iff₀ (by positivity)]; nlinarith
    rw [e1]; linarith
  obtain ⟨l1, l2⟩ := sqrt23_bounds
  have p0 : 0 ≤ 1 / √23 - 24 / 23 * δ := by
    have : 0.2 ≤ 1 / √23 := by rw [le_div_iff₀ r0]; linarith
    linarith
  have m := mul_le_mul t1 q1 (by
    have : 2.1 / R ≤ 1 := by rw [div_le_one R0]; linarith
    linarith) (p0.trans t1)
  refine le_trans ?_ m
  have e3 : (1 / √23 - 24 / 23 * δ) * (R - 2.1 / R) =
      R / √23 - 24 / 23 * 1.01 - 2.1 / R * (1 / √23) + 24 / 23 * δ * (2.1 / R) := by
    rw [← dR]; ring
  have e4 : 2.1 / R * (1 / √23) ≤ 0.2625 * 0.21 := by
    refine mul_le_mul ?_ ?_ (by positivity) (by norm_num)
    · rw [div_le_iff₀ R0]; linarith
    · rw [div_le_iff₀ r0]; linarith
  have e5 : 0 ≤ 24 / 23 * δ * (2.1 / R) := by positivity
  rw [e3]; norm_num at e4 ⊢; linarith

/-- The bound for points in general position. -/
theorem Conf.bound (C : Conf X R) (hR : 5 ≤ R) (sat : ∀ p : E, ‖p‖ = R → ∃ x ∈ X, ‖x - p‖ < 2)
    (sep : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → 2 ≤ ‖x - y‖) : (X.card : ℝ) ≤ Sphere.bound R := by
  have hp := pi_pos
  have R0 := C.R0
  have K0 : 0 < K := by unfold K; positivity
  have r3 : 0 < √3 := by positivity
  obtain ⟨g1, g2⟩ := gain_bounds
  obtain ⟨l1, l2⟩ := lead_bounds
  obtain ⟨L, hL⟩ : ∃ L, L = 2 * π / √3 := ⟨_, rfl⟩
  have eL : 12 * π = 6 * √3 * L := by rw [hL]; field_simp; ring
  have q0 : 0 < R ^ 2 - 2 := by nlinarith
  unfold Sphere.bound
  rw [← hL] at l1 l2 ⊢
  by_cases h8 : R ≤ 8
  · have h := core_plain C (by linarith) sat sep
    have h1 : (X.card : ℝ) ≤ 2 + L * (R ^ 2 + 2 + 4 / (R ^ 2 - 2)) := by
      rw [eL] at h
      have : 6 * √3 * X.card ≤ 6 * √3 * (2 + L * (R ^ 2 + 2 + 4 / (R ^ 2 - 2))) := by linarith
      exact le_of_mul_le_mul_left this (by positivity)
    have h2 : 14.511 / (R ^ 2 - 2) ≤ 2.7446 - 0.305 * R := by
      rw [div_le_iff₀ q0]
      nlinarith [mul_nonneg (sub_nonneg.2 hR) (sub_nonneg.2 h8), mul_nonneg (mul_nonneg (sub_nonneg.2 hR) (sub_nonneg.2 h8)) R0.le]
    have h3 : L * (4 / (R ^ 2 - 2)) ≤ 14.511 / (R ^ 2 - 2) := by
      rw [← mul_div_assoc]; gcongr; linarith
    nlinarith
  · push Not at h8
    obtain ⟨ρ, ρ0, h1, h2⟩ := circle_size h8.le
    have h := core C (by linarith) sat sep ρ0 h1
    have m := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 12 * π / K)
    obtain ⟨M, hM⟩ : ∃ M, M = 2 * π / (√3 * K) := ⟨_, rfl⟩
    have eM : 12 * π / K = 6 * √3 * M := by rw [hM]; field_simp; ring
    have eG : M / √23 = gain := by rw [hM]; exact gain_eq
    have hh : (X.card : ℝ) ≤ 2 + L * (R ^ 2 + 2 + 4 / (R ^ 2 - 2)) - M * (R / √23 - 1.12) := by
      have : 6 * √3 * X.card ≤ 6 * √3 * (2 + L * (R ^ 2 + 2 + 4 / (R ^ 2 - 2)) - M * (R / √23 - 1.12)) := by
        rw [eM] at m h; rw [eL] at h; linarith
      exact le_of_mul_le_mul_left this (by positivity)
    have e : M * (R / √23 - 1.12) = gain * R - 1.12 * M := by rw [← eG]; ring
    have M2 : M ≤ 1.4628 := by
      obtain ⟨_, l⟩ := sqrt23_bounds
      have : M = gain * √23 := by rw [← eG]; field_simp
      rw [this]; nlinarith
    have h3 : L * (4 / (R ^ 2 - 2)) ≤ 0.2341 := by
      rw [← mul_div_assoc, div_le_iff₀ q0]; nlinarith
    rw [e] at hh
    nlinarith

end

end CirclePacking.Sphere
