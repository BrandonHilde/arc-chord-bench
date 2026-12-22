import CirclePacking.TurningWaste

/-!
# One direction, all its parallel lines

Fix a direction `α`. The line at offset `t` consists of the points `z` with `pr α z = t`. Where it crosses the
side `x → y`, compare the direction of the side with a reference direction that depends only on the place `z`
(through `eta`). `Psi` adds the misalignment up over all offsets, with a sign for the sense of the crossing, so
`Psi x y + Psi y x = 0`, and a sum over all good triangles reduces to the leaves.

* `eta_lip`: along a line the reference direction turns slowly near the wall, and not at all in the inside;
* `tri_bound`: for one triangle, the three terms add up to at most the misalignment of the angles crossed.
-/

namespace CirclePacking.Turning

open Real intervalIntegral

/-- Offset of `z` in the direction `α`. -/
noncomputable def pr (α : ℝ) (z : ℂ) : ℝ := z.re * cos α + z.im * sin α

lemma pr_sub (α : ℝ) (x y : ℂ) : pr α (y - x) = pr α y - pr α x := by
  simp only [pr, Complex.sub_re, Complex.sub_im]; ring

lemma pr_eq (α : ℝ) (z : ℂ) : pr α z = ‖z‖ * cos (Complex.arg z - α) := by
  rw [pr, cos_sub, ← Complex.norm_mul_cos_arg z, ← Complex.norm_mul_sin_arg z]
  simp only [Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg]
  have h1 := Complex.norm_mul_cos_arg z
  have h2 := Complex.norm_mul_sin_arg z
  linear_combination (-cos α) * h1 - sin α * h2

lemma pr_cont (α : ℝ) : Continuous (pr α) := by unfold pr; fun_prop

lemma pr_abs_le (α : ℝ) (z : ℂ) : |pr α z| ≤ ‖z‖ := by
  rw [pr_eq, abs_mul, abs_of_nonneg (norm_nonneg z)]
  exact mul_le_of_le_one_right (norm_nonneg z) (abs_cos_le_one _)

/-- The reference direction at `z`, constant along a line inside the disk of radius `ρ`. -/
noncomputable def eta (α ρ : ℝ) (z : ℂ) : ℝ := arccos (pr α z / max ‖z‖ ρ)

lemma eta_cont {α ρ : ℝ} (hρ : 0 < ρ) : Continuous (eta α ρ) := by
  unfold eta
  refine continuous_arccos.comp ((pr_cont α).div (by fun_prop) fun z => ?_)
  exact (lt_of_lt_of_le hρ (le_max_right _ _)).ne'

/-- The distance from the foot point along the line, with the inside removed, is a 1-Lipschitz function. -/
lemma depth_lip {α ρ t : ℝ} (hρ : 0 < ρ) {w w' : ℂ} {S S' u u' : ℝ} (hw : pr α w = t) (hw' : pr α w' = t)
    (hS : S = max ‖w‖ ρ) (hS' : S' = max ‖w'‖ ρ) (u0 : 0 ≤ u) (u0' : 0 ≤ u') (hu : u ^ 2 = S ^ 2 - t ^ 2)
    (hu' : u' ^ 2 = S' ^ 2 - t ^ 2) : u - u' ≤ ‖w - w'‖ := by
  -- offset in the perpendicular direction
  have perp : ∀ y : ℂ, pr α y = t → ‖y‖ ^ 2 = t ^ 2 + pr (α + π / 2) y ^ 2 := by
    intro y hy
    rw [← nsq_eq, ← hy, nsq, pr, pr, cos_add_pi_div_two, sin_add_pi_div_two]
    linear_combination (-(y.re ^ 2 + y.im ^ 2)) * sin_sq_add_cos_sq α
  have S1' : ρ ≤ S' := hS' ▸ le_max_right _ _
  have S2' : ‖w'‖ ≤ S' := hS' ▸ le_max_left _ _
  rcases max_cases ‖w‖ ρ with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm] at hS
  · have e1 : u ^ 2 = pr (α + π / 2) w ^ 2 := by rw [hu, hS, perp w hw]; ring
    have e2 : pr (α + π / 2) w' ^ 2 ≤ u' ^ 2 := by
      have h1 := perp w' hw'
      have h2 : ‖w'‖ ^ 2 ≤ S' ^ 2 := pow_le_pow_left₀ (norm_nonneg _) S2' 2
      linarith
    have e3 : u = |pr (α + π / 2) w| := by
      rw [← abs_of_nonneg u0]; exact (sq_eq_sq_iff_abs_eq_abs _ _).1 e1
    have e4 : |pr (α + π / 2) w'| ≤ u' := abs_le_of_sq_le_sq e2 u0'
    have e5 := pr_abs_le (α + π / 2) (w - w')
    rw [pr_sub] at e5
    have e6 := abs_sub_abs_le_abs_sub (pr (α + π / 2) w) (pr (α + π / 2) w')
    linarith
  · have h1 : u ^ 2 ≤ u' ^ 2 := by
      have : S ^ 2 ≤ S' ^ 2 := pow_le_pow_left₀ (hS ▸ hρ.le) (hS ▸ S1') 2
      linarith
    linarith [norm_nonneg (w - w'), le_of_sq_le_sq h1 u0']

lemma eta_lip {α ρ : ℝ} (hρ : 0 < ρ) {z z' : ℂ} (h : pr α z = pr α z') :
    |eta α ρ z - eta α ρ z'| ≤ 2 * ‖z - z'‖ / ρ := by
  have hp := pi_pos
  obtain ⟨t, ht⟩ : ∃ t, t = pr α z := ⟨_, rfl⟩
  have ht' : t = pr α z' := ht.trans h
  -- distance from the foot point along the line, with the inside removed
  have main : ∀ w : ℂ, pr α w = t → ∃ R v : ℝ, ρ ≤ R ∧ |t| ≤ R ∧ 0 ≤ v ∧ v ^ 2 = R ^ 2 - t ^ 2 ∧
      cos (eta α ρ w) = t / R ∧ sin (eta α ρ w) = v / R ∧ R = max ‖w‖ ρ := by
    intro w hw
    obtain ⟨R, hR⟩ : ∃ R, R = max ‖w‖ ρ := ⟨_, rfl⟩
    have h1 : ρ ≤ R := hR ▸ le_max_right _ _
    have h2 : |t| ≤ R := by rw [← hw]; exact (pr_abs_le α w).trans (hR ▸ le_max_left _ _)
    have R0 : 0 < R := lt_of_lt_of_le hρ h1
    have h3 : t ^ 2 ≤ R ^ 2 := sq_le_sq' (by linarith [(abs_le.1 h2).1]) (abs_le.1 h2).2
    have h4 : |t / R| ≤ 1 := by rw [abs_div, abs_of_pos R0, div_le_one R0]; exact h2
    refine ⟨R, √(R ^ 2 - t ^ 2), h1, h2, sqrt_nonneg _, sq_sqrt (by linarith), ?_, ?_, hR⟩
    · rw [eta, hw, ← hR, cos_arccos (abs_le.1 h4).1 (abs_le.1 h4).2]
    · rw [eta, hw, ← hR, sin_arccos, show 1 - (t / R) ^ 2 = (R ^ 2 - t ^ 2) / R ^ 2 by field_simp,
        sqrt_div (by linarith), sqrt_sq R0.le]
  obtain ⟨R, v, r1, r2, v0, v1, c1, s1, hR⟩ := main z ht.symm
  obtain ⟨R', v', r1', r2', v0', v1', c1', s1', hR'⟩ := main z' ht'.symm
  have R0 : 0 < R := lt_of_lt_of_le hρ r1
  have R0' : 0 < R' := lt_of_lt_of_le hρ r1'
  have d1 := depth_lip hρ ht.symm ht'.symm hR hR' v0 v0' v1 v1'
  have d2 := depth_lip hρ ht'.symm ht.symm hR' hR v0' v0 v1' v1
  rw [norm_sub_rev] at d2
  have d3 : |v - v'| ≤ ‖z - z'‖ := by rw [abs_le]; constructor <;> linarith
  have hs : |sin (eta α ρ z - eta α ρ z')| ≤ ‖z - z'‖ / ρ := by
    have e : sin (eta α ρ z - eta α ρ z') = t / R * ((v - v') / R') := by
      rw [sin_sub, c1, c1', s1, s1']; field_simp
    rw [e, abs_mul]
    have a1 : |t / R| ≤ 1 := by rw [abs_div, abs_of_pos R0, div_le_one R0]; exact r2
    have a2 : |(v - v') / R'| ≤ ‖z - z'‖ / ρ := by
      rw [abs_div, abs_of_pos R0']; exact div_le_div₀ (norm_nonneg _) d3 hρ r1'
    calc _ ≤ 1 * (‖z - z'‖ / ρ) := mul_le_mul a1 a2 (abs_nonneg _) (by norm_num)
      _ = _ := one_mul _
  have hd : |eta α ρ z - eta α ρ z'| ≤ π / 2 := by
    have q1 : 0 ≤ eta α ρ z := arccos_nonneg _
    have q2 : 0 ≤ eta α ρ z' := arccos_nonneg _
    have q3 : eta α ρ z ≤ π := arccos_le_pi _
    have q4 : eta α ρ z' ≤ π := arccos_le_pi _
    have m1 : 0 < max ‖z‖ ρ := lt_of_lt_of_le hρ (le_max_right _ _)
    have m2 : 0 < max ‖z'‖ ρ := lt_of_lt_of_le hρ (le_max_right _ _)
    rcases le_total 0 t with h0 | h0
    · have q5 : eta α ρ z ≤ π / 2 := arccos_le_pi_div_two.2 (by rw [← ht]; positivity)
      have q6 : eta α ρ z' ≤ π / 2 := arccos_le_pi_div_two.2 (by rw [← ht']; positivity)
      rw [abs_le]; constructor <;> linarith
    · have q5 : π / 2 ≤ eta α ρ z := by
        rw [eta, ← not_lt, arccos_lt_pi_div_two, not_lt, ← ht]; exact div_nonpos_of_nonpos_of_nonneg h0 m1.le
      have q6 : π / 2 ≤ eta α ρ z' := by
        rw [eta, ← not_lt, arccos_lt_pi_div_two, not_lt, ← ht']; exact div_nonpos_of_nonpos_of_nonneg h0 m2.le
      rw [abs_le]; constructor <;> linarith
  have h5 := mul_le_sin (abs_nonneg _) hd
  rw [← abs_sin_eq_sin_abs_of_abs_le_pi (by linarith)] at h5
  have h6 : |eta α ρ z - eta α ρ z'| ≤ π / 2 * (‖z - z'‖ / ρ) := by
    have : |eta α ρ z - eta α ρ z'| = π / 2 * (2 / π * |eta α ρ z - eta α ρ z'|) := by field_simp
    rw [this]; exact mul_le_mul_of_nonneg_left (h5.trans hs) (by positivity)
  have h7 : π / 2 * (‖z - z'‖ / ρ) ≤ 2 * (‖z - z'‖ / ρ) :=
    mul_le_mul_of_nonneg_right (by linarith [pi_le_four]) (by positivity)
  rw [mul_div_assoc]; linarith

/-! ### Sides -/

/-- The point of the side `x y` at offset `t`. -/
noncomputable def pt (α : ℝ) (x y : ℂ) (t : ℝ) : ℂ :=
  x + (((t - pr α x) / (pr α y - pr α x) : ℝ) : ℂ) * (y - x)

lemma pt_mem {α : ℝ} {x y : ℂ} {t : ℝ} (ht : t ∈ Set.uIcc (pr α x) (pr α y)) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ (pt α x y t).re = x.re + r * (y.re - x.re) ∧
      (pt α x y t).im = x.im + r * (y.im - x.im) ∧ pr α (pt α x y t) = t := by
  obtain ⟨r, hr⟩ : ∃ r, r = (t - pr α x) / (pr α y - pr α x) := ⟨_, rfl⟩
  have e1 : (pt α x y t).re = x.re + r * (y.re - x.re) := by rw [pt, ← hr]; simp
  have e2 : (pt α x y t).im = x.im + r * (y.im - x.im) := by rw [pt, ← hr]; simp
  have e3 : pr α (pt α x y t) = pr α x + r * (pr α y - pr α x) := by
    rw [pr, e1, e2]; simp only [pr]; ring
  rcases Set.mem_uIcc.1 ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rcases (h1.trans h2).eq_or_lt with h | h
    · refine ⟨r, by rw [hr, h]; simp, by rw [hr, h]; simp, e1, e2, ?_⟩
      rw [e3, h, sub_self, mul_zero, add_zero]; linarith
    · have d : 0 < pr α y - pr α x := by linarith
      refine ⟨r, by rw [hr]; exact div_nonneg (by linarith) d.le, by rw [hr, div_le_one d]; linarith, e1, e2, ?_⟩
      rw [e3, hr]; field_simp; ring
  · rcases (h1.trans h2).eq_or_lt with h | h
    · refine ⟨r, by rw [hr, h]; simp, by rw [hr, h]; simp, e1, e2, ?_⟩
      rw [e3, h, sub_self, mul_zero, add_zero]; linarith
    · have d : pr α y - pr α x < 0 := by linarith
      have d' := d.ne
      refine ⟨r, by rw [hr]; exact div_nonneg_of_nonpos (by linarith) d.le,
        by rw [hr, div_le_one_of_neg d]; linarith, e1, e2, ?_⟩
      rw [e3, hr]; field_simp; ring

/-- Misalignment of the side `x y` at offset `t`. -/
noncomputable def H (α ρ : ℝ) (x y : ℂ) (t : ℝ) : ℝ :=
  d6 (Complex.arg (y - x) + (-α - π / 2 - eta α ρ (pt α x y t)))

lemma H_cont {α ρ : ℝ} (hρ : 0 < ρ) (x y : ℂ) : Continuous (H α ρ x y) := by
  unfold H
  refine d6_cont.comp (continuous_const.add (continuous_const.sub ((eta_cont hρ).comp ?_)))
  unfold pt; fun_prop

/-- Signed sum of the misalignment over all lines crossing the side. -/
noncomputable def Psi (α ρ : ℝ) (x y : ℂ) : ℝ := ∫ t in (pr α x)..(pr α y), H α ρ x y t

lemma d6_congr {a b : ℝ} (h : (a : Real.Angle) = b) (c : ℝ) : d6 (a + c) = d6 (b + c) := by
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h
  rw [show a + c = b + c + ((6 * k : ℤ) : ℝ) * (π / 3) by push_cast; linarith, d6_shift]

lemma d6_congr_pi {a b : ℝ} (h : (a : Real.Angle) = b + (π : ℝ)) (c : ℝ) : d6 (a + c) = d6 (b + c) := by
  rw [← Real.Angle.coe_add] at h
  rw [d6_congr h, show b + π + c = b + c + ((3 : ℤ) : ℝ) * (π / 3) by push_cast; ring, d6_shift]

lemma Psi_swap {α ρ : ℝ} {x y : ℂ} (h : x ≠ y) : Psi α ρ x y + Psi α ρ y x = 0 := by
  unfold Psi
  by_cases e : pr α x = pr α y
  · rw [e, integral_same, integral_same, add_zero]
  · rw [integral_symm (pr α x) (pr α y)]
    have : ∀ t, H α ρ x y t = H α ρ y x t := by
      intro t
      have h1 : pt α x y t = pt α y x t := by
        have d1 : pr α y - pr α x ≠ 0 := sub_ne_zero.2 (Ne.symm e)
        have d2 : pr α x - pr α y ≠ 0 := sub_ne_zero.2 e
        have : (t - pr α y) / (pr α x - pr α y) = 1 - (t - pr α x) / (pr α y - pr α x) := by
          rw [div_eq_iff d2]; field_simp; ring
        rw [pt, pt, this]; push_cast; ring
      have h2 : ((Complex.arg (y - x) : ℝ) : Real.Angle) = (Complex.arg (x - y) : ℝ) + (π : ℝ) := by
        rw [← neg_sub x y]; exact Complex.arg_neg_coe_angle (sub_ne_zero.2 h)
      unfold H; rw [h1]; exact d6_congr_pi h2 _
    rw [integral_congr (fun t _ => this t)]; ring

/-- Two sides at a corner differ in direction by the angle there. -/
lemma corner {p u v : ℂ} (hu : u ≠ p) (hv : v ≠ p) (k k' : ℝ) :
    |d6 (Complex.arg (u - p) + k) - d6 (Complex.arg (p - v) + k')| ≤ d6 (ang p u v) + |k - k'| := by
  have hu' := sub_ne_zero.2 hu
  have hv' := sub_ne_zero.2 hv
  have h1 : ((Complex.arg (p - v) : ℝ) : Real.Angle) = (Complex.arg (v - p) : ℝ) + (π : ℝ) := by
    rw [← neg_sub v p]; exact Complex.arg_neg_coe_angle hv'
  have h2 : ((Complex.arg (v - p) : ℝ) : Real.Angle) = ((Complex.arg (u - p) + ang p u v : ℝ) : Real.Angle) := by
    rw [Real.Angle.coe_add, ang, Complex.arg_mul_coe_angle hv' ((map_ne_zero (starRingEnd ℂ)).2 hu'),
      Complex.arg_conj_coe_angle]
    abel
  rw [d6_congr_pi h1, d6_congr h2]
  have key : ∀ a b : ℝ, |d6 a - d6 b| ≤ d6 (a - b) := by
    intro a b
    have h3 := d6_add b (a - b)
    have h4 := d6_add a (b - a)
    rw [show b + (a - b) = a by ring] at h3
    rw [show a + (b - a) = b by ring, show b - a = -(a - b) by ring, d6_neg] at h4
    rw [abs_le]; constructor <;> linarith
  refine (key _ _).trans ?_
  have h5 := d6_add (-ang p u v) (k - k')
  rw [d6_neg] at h5
  rw [show Complex.arg (u - p) + k - (Complex.arg (u - p) + ang p u v + k') = -ang p u v + (k - k') by ring]
  exact h5.trans (add_le_add_right (d6_le_abs _) _)

/-- A line that crosses a triangle meets two sides. Here `b` lies between `a` and `c`. -/
lemma three_mid {g1 g2 g3 : ℝ → ℝ} (c1 : Continuous g1) (c2 : Continuous g2) (c3 : Continuous g3)
    {a b c D1 D3 : ℝ} (hb : b ∈ Set.uIcc a c)
    (h1 : ∀ t ∈ Set.uIcc a b, t ∈ Set.uIcc c a → |g1 t - g3 t| ≤ D1)
    (h3 : ∀ t ∈ Set.uIcc c a, t ∈ Set.uIcc b c → |g3 t - g2 t| ≤ D3) :
    (∫ t in a..b, g1 t) + (∫ t in b..c, g2 t) + (∫ t in c..a, g3 t) ≤ D1 * |b - a| + D3 * |c - b| := by
  have I : ∀ (g : ℝ → ℝ) (u v : ℝ), Continuous g → IntervalIntegrable g MeasureTheory.volume u v :=
    fun g u v h => h.intervalIntegrable u v
  have e : (∫ t in a..b, g1 t) + (∫ t in b..c, g2 t) + (∫ t in c..a, g3 t) =
      (∫ t in a..b, (g1 t - g3 t)) + ∫ t in b..c, (g2 t - g3 t) := by
    rw [integral_sub (I _ _ _ c1) (I _ _ _ c3), integral_sub (I _ _ _ c2) (I _ _ _ c3), integral_symm a c,
      ← integral_add_adjacent_intervals (I g3 a b c3) (I g3 b c c3)]
    ring
  have s1 : Set.uIcc a b ⊆ Set.uIcc c a := by
    rw [Set.uIcc_comm c a]; exact Set.uIcc_subset_uIcc_left hb
  have s2 : Set.uIcc b c ⊆ Set.uIcc c a := by
    rw [Set.uIcc_comm c a]; exact Set.uIcc_subset_uIcc_right hb
  have b1 := norm_integral_le_of_norm_le_const (a := a) (b := b) (f := fun t => g1 t - g3 t) (C := D1)
    fun t ht => h1 t (Set.uIoc_subset_uIcc ht) (s1 (Set.uIoc_subset_uIcc ht))
  have b2 := norm_integral_le_of_norm_le_const (a := b) (b := c) (f := fun t => g2 t - g3 t) (C := D3)
    fun t ht => by
      rw [norm_eq_abs, abs_sub_comm]
      exact h3 t (s2 (Set.uIoc_subset_uIcc ht)) (Set.uIoc_subset_uIcc ht)
  rw [e]
  exact add_le_add ((le_abs_self _).trans b1) ((le_abs_self _).trans b2)

lemma three {g1 g2 g3 : ℝ → ℝ} (c1 : Continuous g1) (c2 : Continuous g2) (c3 : Continuous g3)
    {a b c D1 D2 D3 : ℝ}
    (h1 : ∀ t ∈ Set.uIcc a b, t ∈ Set.uIcc c a → |g1 t - g3 t| ≤ D1)
    (h2 : ∀ t ∈ Set.uIcc b c, t ∈ Set.uIcc a b → |g2 t - g1 t| ≤ D2)
    (h3 : ∀ t ∈ Set.uIcc c a, t ∈ Set.uIcc b c → |g3 t - g2 t| ≤ D3) :
    (∫ t in a..b, g1 t) + (∫ t in b..c, g2 t) + (∫ t in c..a, g3 t) ≤
      ((|a - c| + |b - a| - |c - b|) * D1 + (|b - a| + |c - b| - |a - c|) * D2 +
        (|c - b| + |a - c| - |b - a|) * D3) / 2 := by
  have mid : b ∈ Set.uIcc a c ∨ c ∈ Set.uIcc b a ∨ a ∈ Set.uIcc c b := by
    simp only [Set.mem_uIcc]
    rcases le_total a b with h | h <;> rcases le_total b c with h' | h' <;> rcases le_total a c with h'' | h'' <;>
      tauto
  have len : ∀ u v w : ℝ, v ∈ Set.uIcc u w → |w - u| = |v - u| + |w - v| := by
    intro u v w h
    rcases Set.mem_uIcc.1 h with ⟨h4, h5⟩ | ⟨h4, h5⟩
    · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; ring
    · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; ring
  rcases mid with h | h | h
  · have := three_mid c1 c2 c3 h h1 h3
    have e := len a b c h
    rw [abs_sub_comm c a] at e
    rw [e]; linarith
  · have := three_mid c2 c3 c1 h h2 h1
    have e := len b c a h
    rw [abs_sub_comm a b] at e
    rw [e]; linarith
  · have := three_mid c3 c1 c2 h h3 h2
    have e := len c a b h
    rw [abs_sub_comm b c] at e
    rw [e]; linarith

/-- The corners of a triangle seen in the direction `α`. -/
noncomputable def cornersAt (α : ℝ) (x y w : ℂ) : ℝ :=
  (|pr α (x - w)| + |pr α (y - x)| - |pr α (w - y)|) * d6 (ang x y w) +
  (|pr α (y - x)| + |pr α (w - y)| - |pr α (x - w)|) * d6 (ang y w x) +
  (|pr α (w - y)| + |pr α (x - w)| - |pr α (y - x)|) * d6 (ang w x y)

/-- The three terms of a triangle, when the reference direction changes by at most `e` along lines inside it. -/
theorem tri_bound {α ρ e : ℝ} (hρ : 0 < ρ) {x y w : ℂ} (h1 : y ≠ x) (h2 : w ≠ y) (h3 : x ≠ w)
    (he : ∀ z ∈ convexHull ℝ {x, y, w}, ∀ z' ∈ convexHull ℝ {x, y, w}, pr α z = pr α z' →
      |eta α ρ z - eta α ρ z'| ≤ e) :
    Psi α ρ x y + Psi α ρ y w + Psi α ρ w x ≤
      cornersAt α x y w / 2 + e * (|pr α (y - x)| + |pr α (w - y)| + |pr α (x - w)|) / 2 := by
  have sg : ∀ u ∈ ({x, y, w} : Set ℂ), ∀ v ∈ ({x, y, w} : Set ℂ), ∀ t ∈ Set.uIcc (pr α u) (pr α v),
      pt α u v t ∈ convexHull ℝ {x, y, w} ∧ pr α (pt α u v t) = t := by
    intro u hu v hv t ht
    obtain ⟨r, r0, r1, e1, e2, e3⟩ := pt_mem ht
    refine ⟨segment_subset_convexHull hu hv ⟨1 - r, r, by linarith, r0, by ring, ?_⟩, e3⟩
    apply Complex.ext
    · rw [e1]; simp; ring
    · rw [e2]; simp; ring
  have cr : ∀ p ∈ ({x, y, w} : Set ℂ), ∀ u ∈ ({x, y, w} : Set ℂ), ∀ v ∈ ({x, y, w} : Set ℂ), u ≠ p → v ≠ p →
      ∀ t ∈ Set.uIcc (pr α p) (pr α u), t ∈ Set.uIcc (pr α v) (pr α p) →
      |H α ρ p u t - H α ρ v p t| ≤ d6 (ang p u v) + e := by
    intro p hp u hu v hv hup hvp t ht ht'
    obtain ⟨m1, m2⟩ := sg p hp u hu t ht
    obtain ⟨m3, m4⟩ := sg v hv p hp t ht'
    have := corner hup hvp (-α - π / 2 - eta α ρ (pt α p u t)) (-α - π / 2 - eta α ρ (pt α v p t))
    refine this.trans (add_le_add_right ?_ _)
    rw [show -α - π / 2 - eta α ρ (pt α p u t) - (-α - π / 2 - eta α ρ (pt α v p t)) =
      -(eta α ρ (pt α p u t) - eta α ρ (pt α v p t)) by ring, abs_neg]
    exact he _ m1 _ m3 (m2.trans m4.symm)
  have ix : x ∈ ({x, y, w} : Set ℂ) := by simp
  have iy : y ∈ ({x, y, w} : Set ℂ) := by simp
  have iw : w ∈ ({x, y, w} : Set ℂ) := by simp
  have := three (H_cont hρ x y) (H_cont hρ y w) (H_cont hρ w x) (cr x ix y iy w iw h1 h3.symm)
    (cr y iy w iw x ix h2 h1.symm) (cr w iw x ix y iy h3 h2.symm)
  unfold Psi cornersAt
  rw [pr_sub, pr_sub, pr_sub]
  refine this.trans (le_of_eq ?_)
  ring

end CirclePacking.Turning
