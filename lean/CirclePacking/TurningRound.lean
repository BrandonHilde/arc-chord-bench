import CirclePacking.TurningLines
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Once round the wall

For one direction `α` the leaves contribute at least `b J` to the sum of `Psi`, up to their tilt and `O(1/b)` each
(`leaf_dir`, `leaf_sum`). The reference direction at a place on the wall with polar angle `α + x` is
`x - zig x`: it is 0 on one half of the circle and `2 x` on the other half. This is where `turning_constant` enters.
-/

namespace CirclePacking.Turning

open Real Finset intervalIntegral

/-- Distance to the nearest multiple of `2π`. -/
noncomputable def zig (x : ℝ) : ℝ := arccos (cos x)

lemma zig_le (x : ℝ) (k : ℤ) : zig x ≤ |x - k * (2 * π)| := by
  have h : cos x = cos |x - k * (2 * π)| := by rw [cos_abs, cos_sub_int_mul_two_pi]
  rw [zig, h]
  rcases le_total |x - k * (2 * π)| π with h1 | h1
  · rw [arccos_cos (abs_nonneg _) h1]
  · exact (arccos_le_pi _).trans h1

lemma zig_eq (x : ℝ) : ∃ k : ℤ, zig x = |x - k * (2 * π)| := by
  have hp := pi_pos
  refine ⟨round (x / (2 * π)), ?_⟩
  have h : cos x = cos |x - round (x / (2 * π)) * (2 * π)| := by rw [cos_abs, cos_sub_int_mul_two_pi]
  have h1 : |x - round (x / (2 * π)) * (2 * π)| ≤ π := by
    have e : x - round (x / (2 * π)) * (2 * π) = 2 * π * (x / (2 * π) - round (x / (2 * π))) := by field_simp
    rw [e, abs_mul, abs_of_pos (by positivity)]
    have := abs_sub_round (x / (2 * π))
    nlinarith
  rw [zig, h, arccos_cos (abs_nonneg _) h1]

lemma zig_lip (x y : ℝ) : |zig x - zig y| ≤ |x - y| := by
  have h : ∀ x y : ℝ, zig x - zig y ≤ |x - y| := by
    intro x y
    obtain ⟨k, hk⟩ := zig_eq y
    have h1 := zig_le x k
    have h2 := abs_add_le (x - y) (y - k * (2 * π))
    rw [show x - y + (y - k * (2 * π)) = x - k * (2 * π) by ring] at h2
    linarith
  have h1 := h x y
  have h2 := h y x
  rw [abs_sub_comm] at h2
  rw [abs_le]; constructor <;> linarith

lemma zig_shift (x : ℝ) (k : ℤ) : zig (x + k * (2 * π)) = zig x := by
  rw [zig, cos_add_int_mul_two_pi, zig]

/-- Misalignment between the wall and the reference direction. -/
noncomputable def hh (x : ℝ) : ℝ := d6 (x - zig x)

lemma hh_lip (x y : ℝ) : |hh x - hh y| ≤ 2 * |x - y| := by
  have h1 := d6_lip (x - zig x) (y - zig y)
  have h2 := zig_lip x y
  have h3 := abs_sub (x - y) (zig x - zig y)
  rw [show x - y - (zig x - zig y) = x - zig x - (y - zig y) by ring] at h3
  unfold hh; linarith

lemma hh_shift (x : ℝ) (k : ℤ) : hh (x + k * (2 * π)) = hh x := by
  rw [hh, zig_shift, show x + k * (2 * π) - zig x = x - zig x + ((6 * k : ℤ) : ℝ) * (π / 3) by push_cast; ring,
    d6_shift, hh]

lemma hh_cont : Continuous hh := by
  unfold hh zig
  exact d6_cont.comp (continuous_id.sub (continuous_arccos.comp continuous_cos))

noncomputable def kk (x : ℝ) : ℝ := -sin x * hh x

lemma kk_cont : Continuous kk := by unfold kk; exact continuous_sin.neg.mul hh_cont

lemma kk_per : Function.Periodic kk (2 * π) := by
  intro x
  have := hh_shift x 1
  rw [Int.cast_one, one_mul] at this
  rw [kk, this, sin_add_two_pi, kk]

lemma kk_int (u v : ℝ) : IntervalIntegrable kk MeasureTheory.volume u v := kk_cont.intervalIntegrable u v

/-- Once round the circle. -/
lemma kk_total : ∫ x in (0 : ℝ)..(2 * π), kk x = J := by
  have hp := pi_pos
  have h1 : ∫ x in (0 : ℝ)..π, kk x = 0 := by
    have : ∀ x ∈ Set.uIcc 0 π, kk x = (fun _ => (0 : ℝ)) x := by
      intro x hx
      rw [Set.uIcc_of_le hp.le] at hx
      have h0 : d6 0 = 0 := le_antisymm (by simpa using d6_le_abs 0) (d6_nonneg 0)
      simp only [kk, hh, zig]
      rw [arccos_cos hx.1 hx.2, sub_self, h0, mul_zero]
    rw [integral_congr this]; simp
  have h2 : ∫ x in π..(2 * π), kk x = ∫ y in (-(π / 2))..(π / 2), d6 (2 * y) * cos y := by
    have e := integral_comp_add_right (a := -(π / 2)) (b := π / 2) kk (3 * π / 2)
    rw [show -(π / 2) + 3 * π / 2 = π by ring, show π / 2 + 3 * π / 2 = 2 * π by ring] at e
    rw [← e]
    refine integral_congr fun y hy => ?_
    rw [Set.uIcc_of_le (by linarith)] at hy
    have s1 : sin (y + 3 * π / 2) = -cos y := by
      rw [show y + 3 * π / 2 = y + π / 2 + π by ring, sin_add_pi, sin_add_pi_div_two]
    have s2 : zig (y + 3 * π / 2) = π / 2 - y := by
      rw [zig, show cos (y + 3 * π / 2) = cos (π / 2 - y) by
        rw [show y + 3 * π / 2 = 2 * π - (π / 2 - y) by ring, cos_two_pi_sub]]
      exact arccos_cos (by linarith [hy.2]) (by linarith [hy.1])
    simp only [kk, hh]
    rw [s1, s2, show y + 3 * π / 2 - (π / 2 - y) = 2 * y + ((3 : ℤ) : ℝ) * (π / 3) by push_cast; ring, d6_shift]
    ring
  have c : Continuous fun y : ℝ => d6 (2 * y) * cos y :=
    (d6_cont.comp (continuous_const.mul continuous_id)).mul continuous_cos
  have h3 : ∫ y in (-(π / 2))..0, d6 (2 * y) * cos y = ∫ y in (0 : ℝ)..(π / 2), d6 (2 * y) * cos y := by
    have e := integral_comp_neg (a := 0) (b := π / 2) (fun y : ℝ => d6 (2 * y) * cos y)
    rw [neg_zero] at e
    rw [← e]
    refine integral_congr fun y _ => ?_
    simp only [cos_neg]
    rw [show 2 * -y = -(2 * y) by ring, d6_neg]
  rw [← integral_add_adjacent_intervals (kk_int 0 π) (kk_int π (2 * π)), h1, h2,
    ← integral_add_adjacent_intervals (c.intervalIntegrable _ 0) (c.intervalIntegrable 0 _), h3, zero_add]
  linarith [turning_constant]

/-- The contribution of the wall from polar angle `α` on. -/
noncomputable def EE (x : ℝ) : ℝ := ∫ y in (0 : ℝ)..x, kk y

lemma EE_shift (x : ℝ) (n : ℤ) : EE (x + n * (2 * π)) = EE x + n * J := by
  have h1 := kk_per.intervalIntegral_add_zsmul_eq n x kk_int
  rw [kk_per.intervalIntegral_add_eq x 0, zero_add, kk_total, zsmul_eq_mul, zsmul_eq_mul] at h1
  rw [EE, EE, ← h1, integral_add_adjacent_intervals (kk_int _ _) (kk_int _ _)]

lemma EE_step (x : ℝ) {ψ : ℝ} (h : 0 ≤ ψ) :
    |EE (x + ψ) - EE x - (cos (x + ψ) - cos x) * hh x| ≤ 2 * ψ ^ 2 := by
  have e1 : EE (x + ψ) - EE x = ∫ y in x..(x + ψ), kk y := by
    rw [EE, EE, integral_interval_sub_left (kk_int _ _) (kk_int _ _)]
  have e2 : (cos (x + ψ) - cos x) * hh x = ∫ y in x..(x + ψ), -sin y * hh x := by
    rw [integral_mul_const, integral_neg, integral_sin]; ring
  have i2 : IntervalIntegrable (fun y => -sin y * hh x) MeasureTheory.volume x (x + ψ) :=
    (by fun_prop : Continuous fun y : ℝ => -sin y * hh x).intervalIntegrable _ _
  rw [e1, e2, ← integral_sub (kk_int _ _) i2]
  have := norm_integral_le_of_norm_le_const (a := x) (b := x + ψ) (f := fun y => kk y - -sin y * hh x)
    (C := 2 * ψ) (fun y hy => by
      rw [Set.uIoc_of_le (by linarith)] at hy
      have h1 := hh_lip y x
      rw [abs_of_nonneg (by linarith [hy.1] : 0 ≤ y - x)] at h1
      rw [kk, show -sin y * hh y - -sin y * hh x = -sin y * (hh y - hh x) by ring, norm_eq_abs, abs_mul, abs_neg]
      calc |sin y| * |hh y - hh x| ≤ 1 * (2 * ψ) :=
            mul_le_mul (abs_sin_le_one y) (by linarith [hy.2]) (abs_nonneg _) (by norm_num)
        _ = 2 * ψ := one_mul _)
  rw [norm_eq_abs, show x + ψ - x = ψ by ring, abs_of_nonneg h] at this
  linarith

/-! ### One leaf -/

lemma ang_lift {p z : ℂ} (hp : p ≠ 0) (hz : z ≠ 0) :
    ((Complex.arg z : ℝ) : Real.Angle) = ((Complex.arg p + ang 0 p z : ℝ) : Real.Angle) := by
  rw [Real.Angle.coe_add, ang, sub_zero, sub_zero,
    Complex.arg_mul_coe_angle hz ((map_ne_zero (starRingEnd ℂ)).2 hp), Complex.arg_conj_coe_angle]
  abel

lemma small_ang {b : ℝ} (hb : 100 ≤ b) {p z : ℂ} (hp : b - 2 ≤ ‖p‖) (hz : b - 2 ≤ ‖z‖) (h : ‖z - p‖ ≤ 4) :
    |ang 0 p z| ≤ 7 / b := by
  have hpi := pi_pos
  have b0 : 0 < b := by linarith
  have p0 : 0 < ‖p‖ := by linarith
  have z0 : 0 < ‖z‖ := by linarith
  have d : 0 < dt (p - 0) (z - 0) := by
    have e : 2 * dt (p - 0) (z - 0) = ‖p‖ ^ 2 + ‖z‖ ^ 2 - ‖z - p‖ ^ 2 := by
      rw [← nsq_eq, ← nsq_eq, ← nsq_eq]
      simp only [nsq, dt, Complex.sub_re, Complex.sub_im, Complex.zero_re, Complex.zero_im]; ring
    have h1 : ‖z - p‖ ^ 2 ≤ 4 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    have h2 : (98 : ℝ) ^ 2 ≤ ‖p‖ ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
    have h3 : 0 ≤ ‖z‖ ^ 2 := by positivity
    linarith
  have hr : |ang 0 p z| < π / 2 := by
    rw [← mul_conj_re] at d; exact Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl d)
  have hs : ‖p‖ * ‖z‖ * |sin (ang 0 p z)| ≤ ‖p‖ * 4 := by
    have h1 := Complex.norm_mul_sin_arg ((z - 0) * (starRingEnd ℂ) (p - 0))
    rw [mul_conj_im, norm_mul, RCLike.norm_conj, sub_zero, sub_zero] at h1
    have h2 : |crs p z| ≤ ‖p‖ * ‖z - p‖ := by
      apply abs_le_of_sq_le_sq _ (by positivity)
      rw [mul_pow, ← nsq_eq, ← nsq_eq]
      simp only [nsq, crs, Complex.sub_re, Complex.sub_im]
      nlinarith [sq_nonneg (p.re * (z.re - p.re) + p.im * (z.im - p.im))]
    have h3 : ‖p‖ * ‖z‖ * |sin (ang 0 p z)| = |crs p z| := by
      rw [← h1, abs_mul, abs_of_nonneg (mul_nonneg z0.le p0.le), ang, sub_zero, sub_zero]; ring
    rw [h3]; exact h2.trans (mul_le_mul_of_nonneg_left h p0.le)
  have h4 : ‖z‖ * |sin (ang 0 p z)| ≤ 4 := by
    rw [mul_assoc] at hs; exact le_of_mul_le_mul_left hs p0
  have h5 := mul_le_sin (abs_nonneg _) hr.le
  rw [← abs_sin_eq_sin_abs_of_abs_le_pi (by linarith)] at h5
  have h6 : (b - 2) * (2 / π * |ang 0 p z|) ≤ 4 :=
    (mul_le_mul hz h5 (by positivity) z0.le).trans h4
  rw [le_div_iff₀ b0]
  have h7 : (b - 2) * |ang 0 p z| ≤ 2 * π := by
    have : (b - 2) * |ang 0 p z| = π / 2 * ((b - 2) * (2 / π * |ang 0 p z|)) := by field_simp
    rw [this]; nlinarith
  have h8 := pi_lt_d2
  have h9 : 0 ≤ |ang 0 p z| := abs_nonneg _
  nlinarith

lemma eta_wall {α ρ : ℝ} {z : ℂ} (h0 : 0 < ρ) (h : ρ ≤ ‖z‖) : eta α ρ z = zig (Complex.arg z - α) := by
  have : 0 < ‖z‖ := by linarith
  rw [eta, max_eq_left h, pr_eq, zig, mul_div_cancel_left₀ _ this.ne']

/-- A function of the end points only, which drops out when the leaves are added up. -/
noncomputable def GG (α b : ℝ) (z : ℂ) : ℝ := (b - ‖z‖) * cos (Complex.arg z - α) * hh (Complex.arg z - α)

theorem leaf_dir {b s : ℝ} {p q c : ℂ} (L : Leaf b p q c s) (hb : 100 ≤ b) (α : ℝ) :
    b * (EE (Complex.arg p - α + ang 0 p q) - EE (Complex.arg p - α)) - (GG α b q - GG α b p) -
      (|pr α (q - p)| * (d6 (tl p q) + 14 / b) + 130 / b) ≤ Psi α (b - 2) p q := by
  have b0 : 0 < b := by linarith
  have ρ0 : 0 < b - 2 := by linarith
  have nr : ∀ z : ℂ, (b - 2) ^ 2 ≤ nsq z → b - 2 ≤ ‖z‖ := by
    intro z hz; rw [nsq_eq] at hz; exact le_of_sq_le_sq hz (norm_nonneg z)
  have p1 := nr p (L.near hb L.pc.le)
  have q1 := nr q (L.near hb L.qc.le)
  have p2 : ‖p‖ ≤ b := by have := L.hp; rw [nsq_eq] at this; exact le_of_sq_le_sq this b0.le
  have q2 : ‖q‖ ≤ b := by have := L.hq; rw [nsq_eq] at this; exact le_of_sq_le_sq this b0.le
  have p0 : p ≠ 0 := by rintro rfl; rw [norm_zero] at p1; linarith
  have q0 : q ≠ 0 := by rintro rfl; rw [norm_zero] at q1; linarith
  have l4 := L.len.2
  have m1 := L.mid_ge hb
  have m0 : mid p q ≠ 0 := by intro e; rw [e, norm_zero] at m1; linarith
  obtain ⟨x, hx⟩ : ∃ x, x = Complex.arg p - α := ⟨_, rfl⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ, ψ = ang 0 p q := ⟨_, rfl⟩
  have ψ0 : 0 ≤ ψ := by
    rw [hψ]; exact (ang_pos (by rw [cz]; linarith [L.left hb])).1.le
  have ψ7 : ψ ≤ 7 / b := by
    have := small_ang hb p1 q1 l4.le
    rw [← hψ, abs_of_nonneg ψ0] at this; exact this
  -- the direction of the leaf
  have mp : ‖mid p q - p‖ ≤ 4 := by
    have : mid p q - p = ((1 / 2 : ℝ) : ℂ) * (q - p) := by
      apply Complex.ext <;> simp [mid] <;> ring
    rw [this, norm_mul, Complex.norm_real, norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
  have am := small_ang hb p1 m1 mp
  have dir : ((Complex.arg (q - p) : ℝ) : Real.Angle) =
      ((tl p q + π / 2 + Complex.arg p + ang 0 p (mid p q) : ℝ) : Real.Angle) := by
    have hqp : q - p ≠ 0 := by
      intro e; have := L.len.1; rw [e, norm_zero] at this; linarith
    have h1 := ang_lift p0 m0
    have h2 : ((tl p q : ℝ) : Real.Angle) = (Complex.arg (q - p) : ℝ) - ((π / 2 + Complex.arg (mid p q) : ℝ) : Real.Angle) := by
      have hI := mul_ne_zero Complex.I_ne_zero m0
      rw [tl, Complex.arg_mul_coe_angle hqp ((map_ne_zero (starRingEnd ℂ)).2 hI), Complex.arg_conj_coe_angle,
        Complex.arg_mul_coe_angle Complex.I_ne_zero m0, Complex.arg_I, Real.Angle.coe_add]
      abel
    rw [show tl p q + π / 2 + Complex.arg p + ang 0 p (mid p q) =
      tl p q + (π / 2 + (Complex.arg p + ang 0 p (mid p q))) by ring, Real.Angle.coe_add, h2,
      Real.Angle.coe_add (π / 2), Real.Angle.coe_add (π / 2), h1]
    abel
  -- the misalignment along the leaf
  have pw : ∀ t ∈ Set.uIoc (pr α p) (pr α q), ‖H α (b - 2) p q t - hh x‖ ≤ d6 (tl p q) + 14 / b := by
    intro t ht
    obtain ⟨r, r0, r1, e1, e2, _⟩ := pt_mem (Set.uIoc_subset_uIcc ht)
    obtain ⟨z, hz⟩ : ∃ z, z = pt α p q t := ⟨_, rfl⟩
    rw [← hz] at e1 e2
    have z1 := nr z (L.near hb (L.seg r0 r1 e1 e2))
    have z0 : z ≠ 0 := by rintro e; rw [e, norm_zero] at z1; linarith
    have zp : ‖z - p‖ ≤ 4 := by
      have : z - p = (r : ℂ) * (q - p) := by
        apply Complex.ext <;> simp [e1, e2]
      rw [this, norm_mul, Complex.norm_real, norm_eq_abs, abs_of_nonneg r0]
      nlinarith [norm_nonneg (q - p)]
    have az := small_ang hb p1 z1 zp
    have ez : eta α (b - 2) z = zig (x + ang 0 p z) := by
      rw [eta_wall ρ0 z1]
      obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (ang_lift p0 z0)
      rw [show Complex.arg z - α = x + ang 0 p z + k * (2 * π) by rw [hx]; linarith, zig_shift]
    have h1 := zig_lip (x + ang 0 p z) x
    rw [show x + ang 0 p z - x = ang 0 p z by ring] at h1
    rw [H, ← hz, d6_congr dir, ez, hh, norm_eq_abs]
    have h2 := d6_add (x - zig x) (tl p q + (ang 0 p (mid p q) - (zig (x + ang 0 p z) - zig x)))
    have h3 := d6_add (tl p q + π / 2 + Complex.arg p + ang 0 p (mid p q) + (-α - π / 2 - zig (x + ang 0 p z)))
      (-(tl p q + (ang 0 p (mid p q) - (zig (x + ang 0 p z) - zig x))))
    rw [d6_neg] at h3
    have h4 := d6_add (tl p q) (ang 0 p (mid p q) - (zig (x + ang 0 p z) - zig x))
    have h5 := d6_le_abs (ang 0 p (mid p q) - (zig (x + ang 0 p z) - zig x))
    have h6 := abs_sub (ang 0 p (mid p q)) (zig (x + ang 0 p z) - zig x)
    have h7 : (14 : ℝ) / b = 7 / b + 7 / b := by ring
    rw [show x - zig x + (tl p q + (ang 0 p (mid p q) - (zig (x + ang 0 p z) - zig x))) =
      tl p q + π / 2 + Complex.arg p + ang 0 p (mid p q) + (-α - π / 2 - zig (x + ang 0 p z)) by rw [hx]; ring] at h2
    rw [show tl p q + π / 2 + Complex.arg p + ang 0 p (mid p q) + (-α - π / 2 - zig (x + ang 0 p z)) +
      -(tl p q + (ang 0 p (mid p q) - (zig (x + ang 0 p z) - zig x))) = x - zig x by rw [hx]; ring] at h3
    rw [abs_le]; constructor <;> linarith
  have I1 := norm_integral_le_of_norm_le_const pw
  have i1 : IntervalIntegrable (H α (b - 2) p q) MeasureTheory.volume (pr α p) (pr α q) :=
    (H_cont ρ0 p q).intervalIntegrable _ _
  rw [integral_sub i1 (continuous_const.intervalIntegrable _ _), integral_const, smul_eq_mul, norm_eq_abs,
    ← pr_sub] at I1
  have I2 := (abs_le.1 I1).1
  -- the ends
  have ep : pr α p = ‖p‖ * cos x := by rw [pr_eq, hx]
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (ang_lift p0 q0)
  have hq' : Complex.arg q - α = x + ψ + k * (2 * π) := by rw [hx, hψ]; linarith
  have eq : pr α q = ‖q‖ * cos (x + ψ) := by rw [pr_eq, hq', cos_add_int_mul_two_pi]
  have gq : GG α b q = (b - ‖q‖) * cos (x + ψ) * hh (x + ψ) := by
    rw [GG, hq', cos_add_int_mul_two_pi, hh_shift]
  have gp : GG α b p = (b - ‖p‖) * cos x * hh x := by rw [GG, ← hx]
  have E := abs_le.1 (EE_step x ψ0)
  have h1 := hh_lip (x + ψ) x
  rw [show x + ψ - x = ψ by ring, abs_of_nonneg ψ0] at h1
  have h2 : |(b - ‖q‖) * cos (x + ψ) * (hh (x + ψ) - hh x)| ≤ 2 * 1 * (2 * ψ) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ b - ‖q‖)]
    exact mul_le_mul (mul_le_mul (by linarith) (abs_cos_le_one _) (abs_nonneg _) (by norm_num)) h1 (abs_nonneg _)
      (by norm_num)
  have h3 := (abs_le.1 h2).1
  have h4 : b * (2 * ψ ^ 2) ≤ 98 / b := by
    have : ψ ^ 2 ≤ (7 / b) ^ 2 := pow_le_pow_left₀ ψ0 ψ7 2
    calc b * (2 * ψ ^ 2) ≤ b * (2 * (7 / b) ^ 2) := by gcongr
      _ = 98 / b := by field_simp; norm_num
  have h5 : b * (EE (x + ψ) - EE x - (cos (x + ψ) - cos x) * hh x) ≤ b * (2 * ψ ^ 2) :=
    mul_le_mul_of_nonneg_left E.2 b0.le
  have h6 : (130 : ℝ) / b = 98 / b + 4 * (7 / b) + 4 / b := by ring
  have h7 : 0 ≤ 4 / b := by positivity
  have h8 : pr α (q - p) * hh x = b * ((cos (x + ψ) - cos x) * hh x) - (GG α b q - GG α b p) +
      (b - ‖q‖) * cos (x + ψ) * (hh (x + ψ) - hh x) := by
    rw [pr_sub, gq, gp, ep, eq]; ring
  rw [← hx, ← hψ]
  unfold Psi
  linarith

/-- All leaves together. -/
theorem leaf_sum {X : Finset ℂ} {b : ℝ} (S : Sat X b) (T : Star X) (hb : 100 ≤ b) (α : ℝ) :
    b * J - ∑ e ∈ leaves X, (|pr α (e.2 - e.1)| * (d6 (tl e.1 e.2) + 14 / b) + 130 / b) ≤
      ∑ e ∈ leaves X, Psi α (b - 2) e.1 e.2 := by
  have hp := pi_pos
  have h1 : ∑ e ∈ leaves X, (b * (EE (Complex.arg e.1 - α + ang 0 e.1 e.2) - EE (Complex.arg e.1 - α)) -
      (GG α b e.2 - GG α b e.1) - (|pr α (e.2 - e.1)| * (d6 (tl e.1 e.2) + 14 / b) + 130 / b)) ≤
      ∑ e ∈ leaves X, Psi α (b - 2) e.1 e.2 := by
    refine sum_le_sum ?_
    rintro ⟨p, q⟩ he
    obtain ⟨c, s, L, _⟩ := witness S he
    exact leaf_dir L hb α
  have h2 : ∑ e ∈ leaves X, (EE (Complex.arg e.1 - α + ang 0 e.1 e.2) - EE (Complex.arg e.1 - α)) = J := by
    have key : ∀ e ∈ leaves X, EE (Complex.arg e.1 - α + ang 0 e.1 e.2) - EE (Complex.arg e.1 - α) =
        (EE (Complex.arg e.2 - α) - EE (Complex.arg e.1 - α)) - J / (2 * π) * (Complex.arg e.2 - Complex.arg e.1) +
          J / (2 * π) * ang 0 e.1 e.2 := by
      rintro ⟨p, q⟩ he
      obtain ⟨⟨w, hw⟩, _⟩ := mem_leaves.1 he
      obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (ang_lift (T.zero hw.1) (T.zero hw.2.1))
      have e1 : EE (Complex.arg q - α) = EE (Complex.arg p - α + ang 0 p q) + k * J := by
        rw [← EE_shift]; congr 1; linarith
      have e2 : ang 0 p q = Complex.arg q - Complex.arg p - 2 * π * k := by linarith
      simp only
      rw [e1, show J / (2 * π) * ang 0 p q = J / (2 * π) * (Complex.arg q - Complex.arg p) - k * J by
        rw [e2]; field_simp]
      ring
    rw [sum_congr rfl key, sum_add_distrib, sum_sub_distrib, closed T.gen (fun z => EE (Complex.arg z - α)),
      ← mul_sum, closed T.gen Complex.arg, ← mul_sum, turn T]
    field_simp; ring
  rw [sum_sub_distrib, sum_sub_distrib, closed T.gen (GG α b), ← mul_sum, h2, sub_zero] at h1
  exact h1

end CirclePacking.Turning
