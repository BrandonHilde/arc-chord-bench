import CirclePacking.TurningLeaf

/-!
# The waste behind a leaf

`tl p q` is the signed tilt of the side `p → q` against the tangent direction at its midpoint.

* `tilt_bound`: it is at most `60° + 6/b` for a leaf;
* `leaf_waste`: the waste behind the leaf pays for its tilt and for a long side, up to `O(1/b)`;
* `psi_ge`: a leaf is seen from the middle under an angle of at least `0.8/b`, so there are `O(b)` leaves.
-/

namespace CirclePacking.Turning

open Real

/-! ### The function `d6` -/

lemma d6_le (x : ℝ) (j : ℤ) : d6 x ≤ |x - j * (π / 3)| := by
  have hp : 0 < π / 3 := by positivity
  have h := mul_le_mul_of_nonneg_left (round_le (x / (π / 3)) j) hp.le
  have e : π / 3 * |x / (π / 3) - j| = |x - j * (π / 3)| := by
    rw [← abs_of_pos hp, ← abs_mul, abs_of_pos hp]; congr 1; field_simp
  rw [d6]; linarith

lemma d6_eq (x : ℝ) : ∃ j : ℤ, d6 x = |x - j * (π / 3)| := by
  have hp : 0 < π / 3 := by positivity
  refine ⟨round (x / (π / 3)), ?_⟩
  rw [d6, ← abs_of_pos hp, ← abs_mul, abs_of_pos hp]; congr 1; field_simp

lemma d6_nonneg (x : ℝ) : 0 ≤ d6 x := by unfold d6; positivity

lemma d6_le_abs (x : ℝ) : d6 x ≤ |x| := by simpa using d6_le x 0

lemma d6_add (x y : ℝ) : d6 (x + y) ≤ d6 x + d6 y := by
  obtain ⟨i, hi⟩ := d6_eq x
  obtain ⟨j, hj⟩ := d6_eq y
  have := d6_le (x + y) (i + j)
  rw [hi, hj]
  refine this.trans ?_
  rw [show x + y - ((i + j : ℤ) : ℝ) * (π / 3) = (x - i * (π / 3)) + (y - j * (π / 3)) by push_cast; ring]
  exact abs_add_le _ _

lemma d6_shift (x : ℝ) (j : ℤ) : d6 (x + j * (π / 3)) = d6 x := by
  apply le_antisymm
  · have h := d6_add x (j * (π / 3))
    have := d6_le (j * (π / 3)) j
    rw [sub_self, abs_zero] at this
    linarith
  · have h := d6_add (x + j * (π / 3)) (-(j * (π / 3)))
    have := d6_le (-(j * (π / 3))) (-j)
    rw [show -(j * (π / 3)) - ((-j : ℤ) : ℝ) * (π / 3) = 0 by push_cast; ring, abs_zero] at this
    rw [show x + j * (π / 3) + -(j * (π / 3)) = x by ring] at h
    linarith

lemma d6_neg (x : ℝ) : d6 (-x) = d6 x := by
  have h : ∀ y, d6 (-y) ≤ d6 y := by
    intro y
    obtain ⟨j, hj⟩ := d6_eq y
    have := d6_le (-y) (-j)
    rw [hj]; refine this.trans (le_of_eq ?_)
    rw [← abs_neg]; congr 1; push_cast; ring
  apply le_antisymm (h x)
  have := h (-x); rwa [neg_neg] at this

lemma d6_lip (x y : ℝ) : |d6 x - d6 y| ≤ |x - y| := by
  have h1 := d6_add y (x - y)
  have h2 := d6_add x (y - x)
  rw [show y + (x - y) = x by ring] at h1
  rw [show x + (y - x) = y by ring] at h2
  have h3 := d6_le_abs (x - y)
  have h4 := d6_le_abs (y - x)
  rw [abs_sub_comm] at h4
  rw [abs_le]; constructor <;> linarith

lemma d6_cont : Continuous d6 :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun x y => by
    rw [NNReal.coe_one, one_mul, dist_eq, dist_eq]; exact d6_lip x y).continuous

lemma d6_of_abs {x : ℝ} (h : |x| ≤ π / 3) : d6 x = min |x| (π / 3 - |x|) := by
  have hp := pi_pos
  have e : d6 x = d6 |x| := by
    rcases abs_cases x with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
    rw [d6_neg]
  rw [e]
  rcases le_total |x| (π / 6) with h1 | h1
  · rw [d6_up 0 (by simp) (by simpa using h1), min_eq_left (by linarith)]; simp
  · rw [d6_down 0 (by simpa using h1) (by simpa using h), min_eq_right (by linarith)]; simp

/-! ### The tilt -/

/-- The midpoint. -/
noncomputable def mid (p q : ℂ) : ℂ := ⟨(p.re + q.re) / 2, (p.im + q.im) / 2⟩

/-- The signed angle from the tangent direction at the midpoint to `q - p`. -/
noncomputable def tl (p q : ℂ) : ℝ := Complex.arg ((q - p) * (starRingEnd ℂ) (Complex.I * mid p q))

lemma tl_re (p q : ℂ) : ((q - p) * (starRingEnd ℂ) (Complex.I * mid p q)).re = crs p q := by
  simp [mid, crs]; ring

lemma tl_im (p q : ℂ) : ((q - p) * (starRingEnd ℂ) (Complex.I * mid p q)).im = -(nsq q - nsq p) / 2 := by
  simp [mid, nsq]; ring

lemma tl_norm (p q : ℂ) :
    ‖(q - p) * (starRingEnd ℂ) (Complex.I * mid p q)‖ = ‖mid p q‖ * ‖q - p‖ := by
  rw [norm_mul, RCLike.norm_conj, norm_mul, Complex.norm_I, one_mul, mul_comm]

lemma tl_cos (p q : ℂ) : ‖mid p q‖ * ‖q - p‖ * cos (tl p q) = crs p q := by
  have := Complex.norm_mul_cos_arg ((q - p) * (starRingEnd ℂ) (Complex.I * mid p q))
  rwa [tl_norm, tl_re] at this

lemma tl_sin (p q : ℂ) : ‖mid p q‖ * ‖q - p‖ * sin (tl p q) = -(nsq q - nsq p) / 2 := by
  have := Complex.norm_mul_sin_arg ((q - p) * (starRingEnd ℂ) (Complex.I * mid p q))
  rwa [tl_norm, tl_im] at this

lemma tl_lt {p q : ℂ} (h : 0 < crs p q) : |tl p q| < π / 2 :=
  Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (by rw [tl_re]; exact h))

/-- A little more than 60 degrees of tilt costs little. -/
lemma steep {l c S y : ℝ} (l2 : 2 ≤ l) (l4 : l ≤ 4) (y0 : 0 < y) (c0 : 0 ≤ c) (c1 : c ≤ 1)
    (hc : cos (π / 3) - y ≤ c) (hS : sin (π / 3) - y ≤ S) :
    1 / 2 * l * cos (π / 3) * (l * sin (π / 3) + √3) - 20 * y ≤ l * c * (l * S) / 2 + √3 / 2 * (l * c) := by
  obtain ⟨r1, r2⟩ := sqrt3_bounds
  obtain ⟨C, hC⟩ : ∃ C, C = cos (π / 3) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = sin (π / 3) := ⟨_, rfl⟩
  have T0 : 0 ≤ T := by rw [hT, sin_pi_div_three]; positivity
  have T1 : T ≤ 1 := by rw [hT]; exact sin_le_one _
  rw [← hC] at hc ⊢
  rw [← hT] at hS ⊢
  have h1 : C * T - 2 * y ≤ c * S := by
    have e1 : (C - c) * T ≤ y * 1 := by
      rcases le_total C c with h | h
      · linarith [mul_nonneg (sub_nonneg.2 h) T0]
      · exact mul_le_mul (by linarith) T1 T0 y0.le
    have e2 : c * (T - S) ≤ 1 * y := by
      rcases le_total T S with h | h
      · linarith [mul_nonneg c0 (sub_nonneg.2 h)]
      · exact mul_le_mul c1 (by linarith) (by linarith) (by norm_num)
    linarith
  have ll : l * l ≤ 16 := by nlinarith
  have h2 : l * l * (C * T - 2 * y) ≤ l * l * (c * S) := mul_le_mul_of_nonneg_left h1 (mul_self_nonneg l)
  have h3 : l * l * (2 * y) ≤ 16 * (2 * y) := mul_le_mul_of_nonneg_right ll (by linarith)
  have h4 : l * (C - y) ≤ l * c := mul_le_mul_of_nonneg_left hc (by linarith)
  have h5 : l * y ≤ 4 * y := mul_le_mul_of_nonneg_right l4 y0.le
  have h6 : √3 / 2 * (l * C - 4 * y) ≤ √3 / 2 * (l * c) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h7 : √3 * y ≤ 1.7321 * y := mul_le_mul_of_nonneg_right r2.le y0.le
  linarith

lemma t_le_steep {l : ℝ} (l2 : 2 ≤ l) :
    t l ≤ 1 / 2 * l * cos (π / 3) * (l * sin (π / 3) + √3) - √3 := by
  have hp := pi_pos
  have W2 := wall_inequality (ℓ := l) (τ := π / 3) l2 (by positivity) le_rfl
  rw [sub_self, min_eq_right (by positivity), mul_zero] at W2
  have := nonneg_of_mul_nonneg_right W2 K_pos
  unfold t; linarith

lemma d6_steep {l x y : ℝ} (l0 : 0 ≤ l) (l4 : l ≤ 4) (y0 : 0 < y) (hy : y = |x| - π / 3) :
    2 / π * l * d6 x ≤ 4 * y := by
  have hp := pi_gt_three
  have D : d6 x ≤ y := by
    have h1 : d6 x = d6 |x| := by
      rcases abs_cases x with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
      rw [d6_neg]
    have h2 := d6_le |x| 1
    rw [Int.cast_one, one_mul, ← hy, abs_of_pos y0] at h2
    rw [h1]; exact h2
  have h1 : 2 / π ≤ 1 := by rw [div_le_one pi_pos]; linarith
  have h2 : 2 / π * l ≤ 1 * 4 := mul_le_mul h1 l4 l0 (by norm_num)
  exact mul_le_mul (by linarith) D (d6_nonneg _) (by norm_num)

namespace Leaf

variable {b s : ℝ} {p q c : ℂ}

lemma len (L : Leaf b p q c s) : 2 ≤ ‖q - p‖ ∧ ‖q - p‖ < 4 := by
  have h1 := L.long
  have h2 := L.short
  rw [nsq_eq] at h1 h2
  constructor <;> nlinarith [norm_nonneg (q - p)]

lemma mid_ge (L : Leaf b p q c s) (hb : 100 ≤ b) : b - 2 ≤ ‖mid p q‖ := by
  have h := L.near hb (L.seg (r := 1 / 2) (by norm_num) (by norm_num) (z := mid p q)
    (by simp only [mid]; ring) (by simp only [mid]; ring))
  rw [nsq_eq] at h
  nlinarith [norm_nonneg (mid p q)]

lemma tilt_bound (L : Leaf b p q c s) (hb : 100 ≤ b) : |tl p q| ≤ π / 3 + 6 / b := by
  have hp := pi_pos
  have hp3 := pi_gt_three
  have hp4 := pi_lt_d2
  have hs := sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  obtain ⟨r1, r2⟩ := sqrt3_bounds
  have b0 : 0 < b := by linarith
  have h1 := L.left hb
  have N0 : 0 < crs p q := by linarith
  obtain ⟨h2, h3⟩ := L.tilt_c
  have hmu := L.mid_ge hb
  obtain ⟨l2, l4⟩ := L.len
  have h4 := L.sl
  have h5 := L.crs_pq
  have e : dt c (q - p) = (nsq q - nsq p) / 2 := by
    simp only [dt, nsq, Complex.sub_re, Complex.sub_im, L.cre, L.cim]; ring
  have h6 : |(nsq q - nsq p) / 2| ≤ √3 * (crs p q + 8) := by
    have : |(nsq q - nsq p) / 2| ≤ √3 * crs c (q - p) := by
      apply abs_le_of_sq_le_sq _ (by positivity)
      rw [← e, mul_pow, hs]; exact h3
    exact this.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have c1 := tl_cos p q
  have c2 := tl_sin p q
  obtain ⟨m, hm⟩ : ∃ m, m = ‖mid p q‖ * ‖q - p‖ := ⟨_, rfl⟩
  rw [← hm] at c1 c2
  have m0 : 2 * (b - 2) ≤ m := by rw [hm]; nlinarith
  have hsin : m * |sin (tl p q)| = |(nsq q - nsq p) / 2| := by
    rw [show m * |sin (tl p q)| = |m * sin (tl p q)| by rw [abs_mul, abs_of_pos (show 0 < m by linarith)],
      c2, ← abs_neg]
    congr 1; ring
  by_contra hh
  push Not at hh
  have ht := tl_lt N0
  obtain ⟨y, hy⟩ : ∃ y, y = |tl p q| - π / 3 := ⟨_, rfl⟩
  have y0 : 6 / b < y := by linarith
  have y1 : 0 < y := lt_trans (by positivity) y0
  have a1 : sin |tl p q| = |sin (tl p q)| :=
      (abs_sin_eq_sin_abs_of_abs_le_pi (by linarith [pi_pos])).symm
  have a2 : 2 * sin y = |sin (tl p q)| - √3 * cos (tl p q) := by
    rw [hy, sin_sub, a1, cos_abs, cos_pi_div_three, sin_pi_div_three]; ring
  have a3 : 2 / π * y ≤ sin y := mul_le_sin y1.le (by linarith)
  have a4 : m * (2 * sin y) ≤ 8 * √3 := by
    rw [a2, mul_sub, hsin]
    have : m * (√3 * cos (tl p q)) = √3 * crs p q := by rw [← c1]; ring
    linarith
  have a5 : (3 : ℝ) * (6 / b) < π * y := by
    have : (3 : ℝ) * (6 / b) < 3 * y := by linarith
    nlinarith
  have a6 : 0.63 * (6 / b) ≤ sin y := by
    have : 0.63 ≤ 2 / π := by rw [le_div_iff₀ hp]; linarith
    have := mul_le_mul_of_nonneg_right this y1.le
    linarith
  have a7 : 2 * (b - 2) * (2 * (0.63 * (6 / b))) ≤ m * (2 * sin y) :=
    mul_le_mul m0 (by linarith) (by positivity) (by linarith)
  have a8 : 2 * (b - 2) * (2 * (0.63 * (6 / b))) = 15.12 - 30.24 / b := by field_simp; ring
  have a9 : 30.24 / b ≤ 0.3024 := by rw [div_le_iff₀ b0]; linarith
  linarith

/-- The angle under which a leaf is seen from the middle, as the sum of its two halves. -/
lemma psi_eq (L : Leaf b p q c s) (hb : 100 ≤ b) :
    0 < dt p (mid p q) ∧ 0 < dt q (mid p q) ∧
    ang 0 p q = arctan (crs p q / 2 / dt p (mid p q)) + arctan (crs p q / 2 / dt q (mid p q)) := by
  have hN := L.left hb
  have N0 : 0 < crs p q := by linarith
  have hp1 := L.near hb L.pc.le
  have hq1 := L.near hb L.qc.le
  have e1 : dt p (mid p q) = (3 * nsq p + nsq q - nsq (q - p)) / 4 := by
    simp only [dt, mid, nsq, Complex.sub_re, Complex.sub_im]; ring
  have e2 : dt q (mid p q) = (3 * nsq q + nsq p - nsq (q - p)) / 4 := by
    simp only [dt, mid, nsq, Complex.sub_re, Complex.sub_im]; ring
  have B : 9604 ≤ (b - 2) ^ 2 := by nlinarith
  have d1 : 0 < dt p (mid p q) := by rw [e1]; linarith [L.short]
  have d2 : 0 < dt q (mid p q) := by rw [e2]; linarith [L.short]
  have c1 : crs p (mid p q) = crs p q / 2 := by simp only [crs, mid]; ring
  have c2 : crs (mid p q) q = crs p q / 2 := by simp only [crs, mid]; ring
  have half : ∀ x y : ℂ, 0 < dt x y → ang 0 x y = arctan (crs x y / dt x y) := by
    intro x y h
    have hr : 0 < ((y - 0) * (starRingEnd ℂ) (x - 0)).re := by rw [mul_conj_re, sub_zero, sub_zero]; exact h
    have ha := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hr))
    have ht := Complex.tan_arg ((y - 0) * (starRingEnd ℂ) (x - 0))
    rw [mul_conj_re, mul_conj_im] at ht
    have hx : crs x y / dt x y = crs (x - 0) (y - 0) / dt (x - 0) (y - 0) := by rw [sub_zero, sub_zero]
    rw [ang, hx, ← ht, arctan_tan ha.1 ha.2]
  refine ⟨d1, d2, ?_⟩
  rw [ang_between N0 (by rw [c1]; linarith) (by rw [c2]; linarith), half p _ d1,
    half (mid p q) q (by rw [show dt (mid p q) q = dt q (mid p q) by simp only [dt]; ring]; exact d2), c1, c2,
    show dt (mid p q) q = dt q (mid p q) by simp only [dt]; ring]

/-- Depths and width of a leaf, in the form needed for `wall_edge`. -/
lemma depths (L : Leaf b p q c s) (hb : 100 ≤ b) : ∃ d e : ℝ, 0 ≤ d ∧ d ≤ 3 ∧ 0 ≤ e ∧ e ≤ 3 ∧
    |d - e| = ‖q - p‖ * sin |tl p q| ∧ ‖q - p‖ * cos (tl p q) * (b - (d + e) / 2) = crs p q ∧
    ang 0 p q = arctan (‖q - p‖ * cos (tl p q) / 2 / (b - d)) + arctan (‖q - p‖ * cos (tl p q) / 2 / (b - e)) := by
  have hN := L.left hb
  have N0 : 0 < crs p q := by linarith
  obtain ⟨d1, d2, hψ⟩ := L.psi_eq hb
  have hmu := L.mid_ge hb
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = ‖mid p q‖ := ⟨_, rfl⟩
  rw [← hμ] at hmu
  have μ0 : 0 < μ := by linarith
  have hμ2 : nsq (mid p q) = μ ^ 2 := by rw [nsq_eq, hμ]
  have hcos := tl_cos p q
  have hsin := tl_sin p q
  rw [← hμ] at hcos hsin
  have ht := tl_lt N0
  have hsum : dt p (mid p q) + dt q (mid p q) = 2 * μ ^ 2 := by
    rw [← hμ2]; simp only [dt, nsq, mid]; ring
  have hw : ‖q - p‖ * cos (tl p q) = crs p q / μ := by rw [eq_div_iff μ0.ne']; linarith
  have hw4 : ‖q - p‖ * cos (tl p q) ≤ 4 := by nlinarith [L.len.1, L.len.2, cos_le_one (tl p q)]
  have hw0 : 0 < crs p q / μ := by positivity
  have dep : ∀ z : ℂ, nsq z ≤ b ^ 2 → (b - 2) ^ 2 ≤ nsq z → 0 < dt z (mid p q) →
      crs z (mid p q) ^ 2 = (crs p q / 2) ^ 2 → 0 ≤ b - dt z (mid p q) / μ ∧ b - dt z (mid p q) / μ ≤ 3 := by
    intro z hz hz' h0 hc
    have e1 : dt z (mid p q) ^ 2 + crs z (mid p q) ^ 2 = nsq z * μ ^ 2 := by
      rw [← hμ2]; simp only [dt, crs, nsq]; ring
    have e2 : (dt z (mid p q) / μ) ^ 2 + (crs p q / μ) ^ 2 / 4 = nsq z := by
      rw [hc] at e1; field_simp; linarith
    have h1 : 0 < dt z (mid p q) / μ := by positivity
    have h2 : (crs p q / μ) ^ 2 ≤ 16 := by rw [← hw]; rw [hw] at hw4 ⊢; nlinarith
    constructor
    · have : dt z (mid p q) / μ ≤ b := by
        apply le_of_sq_le_sq _ (by linarith)
        nlinarith [sq_nonneg (crs p q / μ)]
      linarith
    · have : b - 3 ≤ dt z (mid p q) / μ := by
        apply le_of_sq_le_sq _ h1.le
        nlinarith
      linarith
  have c1 : crs p (mid p q) ^ 2 = (crs p q / 2) ^ 2 := by simp only [crs, mid]; ring
  have c2 : crs q (mid p q) ^ 2 = (crs p q / 2) ^ 2 := by simp only [crs, mid]; ring
  obtain ⟨p0, p3⟩ := dep p L.hp (L.near hb L.pc.le) d1 c1
  obtain ⟨q0, q3⟩ := dep q L.hq (L.near hb L.qc.le) d2 c2
  have ar : ∀ y : ℝ, y ≠ 0 → crs p q / μ / 2 / (b - (b - y / μ)) = crs p q / 2 / y := by
    intro y hy; rw [sub_sub_cancel]; field_simp
  refine ⟨_, _, p0, p3, q0, q3, ?_, ?_, ?_⟩
  · have a1 : sin |tl p q| = |sin (tl p q)| :=
      (abs_sin_eq_sin_abs_of_abs_le_pi (by linarith [pi_pos])).symm
    rw [a1, show ‖q - p‖ * |sin (tl p q)| = |‖q - p‖ * sin (tl p q)| by
      rw [abs_mul, abs_of_nonneg (norm_nonneg (q - p))], ← abs_neg]
    have e : dt q (mid p q) - dt p (mid p q) = (nsq q - nsq p) / 2 := by
      simp only [dt, nsq, mid]; ring
    have h1 : ‖q - p‖ * sin (tl p q) = -((nsq q - nsq p) / 2) / μ := by
      rw [eq_div_iff μ0.ne']; linarith
    rw [h1, ← e]; congr 1; field_simp; ring
  · rw [hw]
    have : b - (b - dt p (mid p q) / μ + (b - dt q (mid p q) / μ)) / 2 = μ := by
      have : dt p (mid p q) / μ + dt q (mid p q) / μ = 2 * μ := by
        rw [← add_div, hsum]; field_simp
      linarith
    rw [this]; field_simp
  · rw [hψ, hw, ar _ d1.ne', ar _ d2.ne']

lemma cos_tl (L : Leaf b p q c s) (hb : 100 ≤ b) : 0.44 ≤ cos (tl p q) := by
  have h := L.tilt_bound hb
  have hb' : 6 / b ≤ 0.06 := by rw [div_le_iff₀ (by linarith)]; linarith
  have h1 := pi_gt_three
  have h2 := abs_cos_sub_cos_le (π / 3 + 0.06) (π / 3)
  rw [cos_pi_div_three, show π / 3 + 0.06 - π / 3 = 0.06 by ring, abs_of_pos (by norm_num : (0 : ℝ) < 0.06)] at h2
  have h3 : cos (π / 3 + 0.06) ≤ cos |tl p q| :=
    cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) (by linarith)
  rw [cos_abs] at h3
  linarith [(abs_le.1 h2).1]

/-- A leaf takes up an angle of at least `0.8/b`. -/
theorem psi_ge (L : Leaf b p q c s) (hb : 100 ≤ b) : 0.8 ≤ b * ang 0 p q := by
  obtain ⟨d, e, d0, d3, e0, e3, _, _, h⟩ := L.depths hb
  have hc := L.cos_tl hb
  obtain ⟨l2, l4⟩ := L.len
  have w0 : 0.88 ≤ ‖q - p‖ * cos (tl p q) := by nlinarith
  have w4 : ‖q - p‖ * cos (tl p q) ≤ 4 := by nlinarith [cos_le_one (tl p q)]
  have h1 := (half_edge (by linarith : 30 ≤ b) (by linarith) w4 d0 d3).2
  have h2 := (half_edge (by linarith : 30 ≤ b) (by linarith) w4 e0 e3).2
  have h3 : 0.123 / b ≤ 0.00123 := by rw [div_le_iff₀ (by linarith)]; linarith
  rw [h, mul_add]; linarith

/-- The waste behind a leaf. -/
theorem leaf_waste (L : Leaf b p q c s) (hb : 100 ≤ b) : 2 / π * ‖q - p‖ * d6 (tl p q) ≤
    K * ((b ^ 2 * ang 0 p q / 2 - crs p q / 2 + √3 / 2 * (b * ang 0 p q) - √3) - t ‖q - p‖ + 200 / b) := by
  have hp := pi_pos
  have hp3 := pi_gt_three
  have b0 : 0 < b := by linarith
  obtain ⟨r1, r2⟩ := sqrt3_bounds
  obtain ⟨d, e, d0, d3, e0, e3, hde, hcr, hψ⟩ := L.depths hb
  obtain ⟨l2, l4⟩ := L.len
  have T := L.tilt_bound hb
  have hc := L.cos_tl hb
  obtain ⟨l, hl⟩ : ∃ l, l = ‖q - p‖ := ⟨_, rfl⟩
  rw [← hl] at hde hcr hψ l2 l4 ⊢
  have hcr' : crs p q / 2 = (b * (l * cos (tl p q)) - l * cos (tl p q) / 2 * (d + e)) / 2 := by
    rw [← hcr]; ring
  rcases le_or_gt |tl p q| (π / 3) with h | h
  · have W := wall_edge (b := b) (ℓ := l) (τ := |tl p q|) (p := d) (q := e) (ψ := ang 0 p q) (by linarith) l2 l4.le
      (abs_nonneg _) h d0 d3 e0 e3 hde (by rw [cos_abs]; exact hψ)
    rw [cos_abs, ← d6_of_abs h, ← hcr'] at W
    refine W.trans (mul_le_mul_of_nonneg_left ?_ K_pos.le)
    have : 4 / b ≤ 200 / b := by gcongr; norm_num
    unfold t; linarith
  · have cc : 0 ≤ cos (tl p q) := by linarith
    have w0 : 0 ≤ l * cos (tl p q) := mul_nonneg (by linarith) cc
    have w4 : l * cos (tl p q) ≤ 4 := by
      have := mul_le_mul l4.le (cos_le_one (tl p q)) cc (by norm_num)
      linarith
    have W := wall_waste (b := b) (w := l * cos (tl p q)) (by linarith) w0 w4 d0 d3 e0 e3 hψ
    rw [← hcr'] at W
    have W3 := t_le_steep l2
    obtain ⟨y, hy⟩ : ∃ y, y = |tl p q| - π / 3 := ⟨_, rfl⟩
    have y0 : 0 < y := by linarith
    have y6 : y ≤ 6 / b := by linarith
    have c1 := (abs_le.1 (abs_cos_sub_cos_le |tl p q| (π / 3))).1
    have c2 := (abs_le.1 (abs_sin_sub_sin_le |tl p q| (π / 3))).1
    rw [← hy, abs_of_pos y0, cos_abs] at c1
    rw [← hy, abs_of_pos y0] at c2
    have s1 : l * sin |tl p q| ≤ d + e := by rw [← hde, abs_le]; constructor <;> linarith only [d0, e0]
    have W4 : l * cos (tl p q) * (l * sin |tl p q|) ≤ l * cos (tl p q) * (d + e) :=
      mul_le_mul_of_nonneg_left s1 w0
    have s7 := steep l2 l4.le y0 (c := cos (tl p q)) (S := sin |tl p q|) cc (cos_le_one _)
      (by linarith only [c1]) (by linarith only [c2])
    have D2 := d6_steep (by linarith : 0 ≤ l) l4.le y0 hy
    have Y0 : 1 * (4 * y) ≤ K * (4 * y) :=
      mul_le_mul_of_nonneg_right (by unfold K; linarith) (by linarith)
    rw [one_mul] at Y0
    refine (D2.trans Y0).trans (mul_le_mul_of_nonneg_left ?_ K_pos.le)
    have Y1 : (200 : ℝ) / b = 24 * (6 / b) + 4 / b + 52 / b := by ring
    have Y2 : 0 ≤ 52 / b := by positivity
    linarith only [W, W3, W4, s7, y6, Y1, Y2, y0]

end Leaf

end CirclePacking.Turning
