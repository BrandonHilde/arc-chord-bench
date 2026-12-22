import CirclePacking.TurningNumbers
import CirclePacking.TurningRound
import CirclePacking.TurningLeaf

/-!
# What a leaf costs

`Leaf.cost` puts together the average over all directions (`leaf_main`) and the numbers (`flat_num`, `steep_num`).
In between, the misalignment at each place of the leaf is bounded by a simple function of the place:

* up to 60 degrees of tilt, by the misalignment at the middle and the turn of the wall from there;
* beyond, by the distance from 60 degrees (`d6_near`), which changes sign along the leaf.
-/

namespace CirclePacking.Turning

open Real

lemma int_abs : ∫ s in (0 : ℝ)..1, |s - 1 / 2| = 1 / 4 := by
  have c : Continuous fun s : ℝ => |s - 1 / 2| := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (ci c 0 (1 / 2)) (ci c (1 / 2) 1)]
  have h1 : ∫ s in (0 : ℝ)..(1 / 2), |s - 1 / 2| = ∫ s in (0 : ℝ)..(1 / 2), (1 / 2 - s) := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le (by norm_num)] at hs
    rw [abs_of_nonpos (by linarith [hs.2])]; ring
  have h2 : ∫ s in (1 / 2 : ℝ)..1, |s - 1 / 2| = ∫ s in (1 / 2 : ℝ)..1, (s - 1 / 2) := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le (by norm_num)] at hs
    exact abs_of_nonneg (by linarith [hs.1])
  rw [h1, h2, intervalIntegral.integral_comp_sub_left (fun s => s) (1 / 2),
    intervalIntegral.integral_comp_sub_right (fun s => s) (1 / 2)]
  norm_num [integral_id]

lemma abs_arctan_le (z : ℝ) : |arctan z| ≤ |z| := by
  have h : ∀ x : ℝ, 0 ≤ x → arctan x ≤ x := by
    intro x hx
    have h1 := lt_tan (x := arctan x)
    rcases hx.eq_or_lt with rfl | h0
    · simp
    · have := h1 (by rw [← arctan_zero]; exact arctan_strictMono h0) (arctan_lt_pi_div_two x)
      rw [tan_arctan] at this; exact this.le
  rcases le_total 0 z with h0 | h0
  · rw [abs_of_nonneg h0, abs_of_nonneg (by rw [← arctan_zero]; exact arctan_strictMono.monotone h0)]; exact h z h0
  · have := h (-z) (by linarith)
    rw [arctan_neg] at this
    rw [abs_of_nonpos h0, abs_of_nonpos (by rw [← arctan_zero]; exact arctan_strictMono.monotone h0)]; exact this

/-- Near 60 degrees. -/
lemma d6_near {x : ℝ} (hx : 0 < 1 + √3 * x) : d6 (arctan x) ≤ |x - √3| / (1 + √3 * x) := by
  have h1 := d6_le (arctan x) 1
  rw [Int.cast_one, one_mul, ← arctan_sqrt_three] at h1
  have h2 := arctan_add (x := x) (y := -√3) (by linarith)
  rw [arctan_neg, ← sub_eq_add_neg] at h2
  rw [h2] at h1
  refine h1.trans ((abs_arctan_le _).trans (le_of_eq ?_))
  rw [abs_div, ← sub_eq_add_neg, show 1 - x * -√3 = 1 + √3 * x by ring,
    abs_of_pos hx]

lemma d6_arctan_abs (x : ℝ) : d6 (arctan x) = d6 (arctan |x|) := by
  rcases abs_cases x with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
  rw [arctan_neg, d6_neg]

/-- The angle at the middle, when it is acute. -/
lemma ang_arctan {x y : ℂ} (h : 0 < dt x y) : ang 0 x y = arctan (crs x y / dt x y) := by
  have hr : 0 < ((y - 0) * (starRingEnd ℂ) (x - 0)).re := by rw [mul_conj_re, sub_zero, sub_zero]; exact h
  have ha := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hr))
  have ht := Complex.tan_arg ((y - 0) * (starRingEnd ℂ) (x - 0))
  rw [mul_conj_re, mul_conj_im, sub_zero, sub_zero] at ht
  rw [ang, ← ht, sub_zero, sub_zero, arctan_tan]
  · simpa using ha.1
  · simpa using ha.2

/-- The misalignment at one place of a leaf tilted by more than 60 degrees: `N = w μ`, `a` is the excess of the tilt, and
`v` the place, counted from the middle of the leaf. -/
lemma steep_at {N A l a D v : ℝ} (N0 : 0 < N) (l0 : 0 < l) (a0 : 0 ≤ a) (al : 2 * a ≤ l ^ 2) (hv : |v| ≤ 1 / 2)
    (hA : |A| = √3 * N + (a + v * l ^ 2)) (hD : D = 4 * N - √3 * (l ^ 2 / 2 - a)) (D0 : 0 < D) :
    4 * l * d6 (arctan (A / N)) ≤ 4 * l / D * ((l ^ 2 - 2 * a) * |v| + 2 * a * (1 / 2 + v)) := by
  have hr := sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have r0 : 0 < √3 := by positivity
  obtain ⟨v3, v4⟩ := abs_le.1 hv
  obtain ⟨z, hz⟩ : ∃ z, z = a + v * l ^ 2 := ⟨_, rfl⟩
  have z1 : -(l ^ 2 / 2 - a) ≤ z := by
    have h1 : -(1 / 2) * l ^ 2 ≤ v * l ^ 2 := mul_le_mul_of_nonneg_right v3 (sq_nonneg l)
    rw [hz]; linarith
  have dl : D ≤ 4 * N + √3 * z := by
    have h2 := mul_le_mul_of_nonneg_left z1 r0.le
    rw [hD]; linarith
  rw [← hz] at hA
  have a2 : 1 + √3 * ((√3 * N + z) / N) = (4 * N + √3 * z) / N := by
    rw [eq_div_iff N0.ne', add_mul, mul_assoc, div_mul_cancel₀ _ N0.ne']; linear_combination N * hr
  have h1 := d6_near (x := (√3 * N + z) / N) (by rw [a2]; exact div_pos (lt_of_lt_of_le D0 dl) N0)
  have e2 : |(√3 * N + z) / N - √3| / (1 + √3 * ((√3 * N + z) / N)) = |z| / (4 * N + √3 * z) := by
    have a1 : (√3 * N + z) / N - √3 = z / N := by field_simp; ring
    rw [a1, a2, abs_div, abs_of_pos N0, div_div_div_cancel_right₀ N0.ne']
  rw [e2] at h1
  have h2 : |z| / (4 * N + √3 * z) ≤ |z| / D := div_le_div_of_nonneg_left (abs_nonneg z) D0 dl
  have h3 : |z| ≤ (l ^ 2 - 2 * a) * |v| + 2 * a * (1 / 2 + v) := by
    have e : z = (l ^ 2 - 2 * a) * v + 2 * a * (1 / 2 + v) := by rw [hz]; ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add (le_of_eq ?_) (le_of_eq ?_))
    · rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ l ^ 2 - 2 * a)]
    · exact abs_of_nonneg (mul_nonneg (by linarith) (by linarith))
  rw [d6_arctan_abs, abs_div, abs_of_pos N0, hA]
  have h4 := div_le_div_of_nonneg_right h3 D0.le
  have h5 := mul_le_mul_of_nonneg_left (h1.trans (h2.trans h4)) (by linarith : 0 ≤ 4 * l)
  refine h5.trans (le_of_eq ?_)
  ring

lemma steep_int (l a D ε : ℝ) :
    ∫ x in (0 : ℝ)..1, (4 * l / D * ((l ^ 2 - 2 * a) * |x - 1 / 2| + 2 * a * (1 / 2 + ε * (x - 1 / 2)))) =
      l * (l ^ 2 + 2 * a) / D := by
  have c1 : Continuous fun x : ℝ => (l ^ 2 - 2 * a) * |x - 1 / 2| := by fun_prop
  have c2 : Continuous fun x : ℝ => 2 * a * (1 / 2 + ε * (x - 1 / 2)) := by fun_prop
  have i2 : ∫ x in (0 : ℝ)..1, (2 * a * (1 / 2 + ε * (x - 1 / 2))) = a := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x => 2 * a * (1 / 2 * x + ε * (x ^ 2 / 2 - 1 / 2 * x))) (fun x _ => ?_) (ci c2 _ _)]
    · ring
    · have h1 := (((hasDerivAt_id x).const_mul (1 / 2)).add ((((hasDerivAt_id x).pow 2).div_const 2).sub
        ((hasDerivAt_id x).const_mul (1 / 2)) |>.const_mul ε)).const_mul (2 * a)
      refine h1.congr_deriv ?_
      simp only [id]; ring
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (ci c1 _ _) (ci c2 _ _),
    intervalIntegral.integral_const_mul, int_abs, i2]
  ring

lemma steep_case {b μ l M N ψ Q : ℝ} (hb : 10 ≤ b) (μ8 : 8 ≤ μ) (N0 : 0 < N) (l2 : 2 ≤ l) (l4 : l < 4)
    (hNM : N ^ 2 + M ^ 2 = μ ^ 2 * l ^ 2) (h : √3 * N ≤ |M|) (st2 : |M| ≤ √3 * N + 2)
    (hE : μ ^ 2 + |M| + l ^ 2 / 4 ≤ b ^ 2) (hψ : ψ = arctan (N / (μ ^ 2 - l ^ 2 / 4)))
    (base : ∀ g : ℝ → ℝ, Continuous g → (∀ x ∈ Set.Icc (0 : ℝ) 1,
      4 * l * d6 (arctan ((M + (x - 1 / 2) * l ^ 2) / N)) ≤ g x) →
      J * (b * ψ) - (J + 4) * ((b ^ 2 * ψ - N) / (2 * (b - 1))) - ∫ x in (0 : ℝ)..1, g x ≤ Q) :
    J * (b * ψ) - (2 * π * K * ((b ^ 2 * ψ - N) / 2 + √3 / 2 * (b * ψ) - √3 - t l) + 10 * J * ψ) ≤ Q := by
  obtain ⟨r1, r2⟩ := sqrt3_bounds
  have μ0 : 0 < μ := by linarith
  have l0 : 0 < l := by linarith
  have hwμ : N / μ * μ = N := by field_simp
  have huμ : |M| / μ * μ = |M| := by field_simp
  have hwu : (N / μ) ^ 2 + (|M| / μ) ^ 2 = l ^ 2 := by
    rw [div_pow, div_pow, sq_abs, ← add_div, hNM]; field_simp
  have F := steep_num (w := N / μ) (u := |M| / μ) (ψ := ψ) hb μ8 (by positivity) hwu l2 l4
    (by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right h μ0.le) (by rw [hwμ, huμ]; exact st2)
    (by rw [huμ]; exact hE) (by rw [hwμ]; exact hψ)
  rw [hwμ, huμ] at F
  obtain ⟨a, ha⟩ : ∃ a, a = |M| - √3 * N := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = 4 * N - √3 * (l ^ 2 / 2 - a) := ⟨_, rfl⟩
  rw [← ha, ← hD] at F
  obtain ⟨D0, F⟩ := F
  have a0 : 0 ≤ a := by linarith
  have a2 : a ≤ 2 := by linarith
  have ll : 2 ^ 2 ≤ l ^ 2 := pow_le_pow_left₀ (by norm_num) l2 2
  -- the leaf is short compared with its distance from the middle
  have N3 : 3 * l ≤ N := by
    by_contra hc
    push Not at hc
    have h1 : √3 * N ≤ 1.7321 * (3 * l) := mul_le_mul r2.le hc.le N0.le (by norm_num)
    have h2 : |M| ^ 2 ≤ (6.2 * l) ^ 2 := pow_le_pow_left₀ (abs_nonneg M) (by linarith) 2
    have h3 : N ^ 2 ≤ (3 * l) ^ 2 := pow_le_pow_left₀ N0.le hc.le 2
    have h4 : 8 ^ 2 * l ^ 2 ≤ μ ^ 2 * l ^ 2 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) μ8 2) (sq_nonneg l)
    rw [sq_abs] at h2
    linarith
  have N4 : l ^ 2 / 2 ≤ √3 * N := by
    have h1 : 1.732 * (3 * l) ≤ √3 * N := mul_le_mul r1.le N3 (by positivity) (by linarith)
    have h2 : l * l ≤ 4 * l := mul_le_mul_of_nonneg_right l4.le l0.le
    linarith
  -- the sense of the tilt
  obtain ⟨ε, he, hMe⟩ : ∃ ε : ℝ, |ε| = 1 ∧ ε * M = |M| := by
    rcases abs_cases M with ⟨h, _⟩ | ⟨h, _⟩
    · exact ⟨1, abs_one, by rw [h, one_mul]⟩
    · exact ⟨-1, by rw [abs_neg, abs_one], by rw [h]; ring⟩
  have B := base (fun x => 4 * l / D * ((l ^ 2 - 2 * a) * |x - 1 / 2| + 2 * a * (1 / 2 + ε * (x - 1 / 2))))
    (by fun_prop) (fun x hx => by
      have v1 : |ε * (x - 1 / 2)| = |x - 1 / 2| := by rw [abs_mul, he, one_mul]
      have v2 : |ε * (x - 1 / 2)| ≤ 1 / 2 := by rw [v1, abs_le]; constructor <;> linarith [hx.1, hx.2]
      have h1 : √3 * N + (a + ε * (x - 1 / 2) * l ^ 2) = ε * (M + (x - 1 / 2) * l ^ 2) := by
        rw [ha, ← hMe]; ring
      have h2 : 0 ≤ √3 * N + (a + ε * (x - 1 / 2) * l ^ 2) := by
        have h3 : -(1 / 2) * l ^ 2 ≤ ε * (x - 1 / 2) * l ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith [(abs_le.1 v2).1]) (sq_nonneg l)
        linarith
      have h3 : |M + (x - 1 / 2) * l ^ 2| = √3 * N + (a + ε * (x - 1 / 2) * l ^ 2) := by
        rw [← abs_of_nonneg h2, h1, abs_mul, he, one_mul]
      have := steep_at N0 l0 a0 (by linarith) v2 h3 hD D0
      rwa [v1] at this)
  rw [steep_int] at B
  linarith

/-- A leaf is tilted by at most a little more than 60 degrees. -/
lemma steep_le {b s μ l M : ℝ} {p q c : ℂ} (L : Leaf b p q c s) (N0 : 0 < crs p q) (l2 : 2 ≤ l)
    (lsq : nsq (q - p) = l ^ 2) (μsq : nsq (on p q (1 / 2)) = μ ^ 2) (hE : μ ^ 2 + |M| + l ^ 2 / 4 ≤ b ^ 2) :
    |M| ≤ √3 * crs p q + 2 := by
  have e1 : nsq c = μ ^ 2 + 2 * s * crs p q + s ^ 2 * l ^ 2 := by
    rw [← μsq, ← lsq]
    simp only [nsq, crs, on, L.cre, L.cim, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring
  have e2 := L.rad
  rw [lsq] at e2
  have e3 := L.out
  rw [e1] at e3
  have ll : 2 ^ 2 ≤ l ^ 2 := pow_le_pow_left₀ (by norm_num) l2 2
  have s1 : 2 * s ≤ √3 := by
    apply le_sqrt_of_sq_le
    have := mul_le_mul_of_nonneg_right ll (by positivity : 0 ≤ 1 / 4 + s ^ 2)
    linarith
  have e4 := mul_le_mul_of_nonneg_right s1 N0.le
  linarith

/-- **The cost of a leaf.** The average of `Psi` over all directions is at least `J b ψ`, less what the area behind
the leaf and `10 J ψ` pay for. -/
theorem Leaf.cost {b s : ℝ} {p q c : ℂ} (L : Leaf b p q c s) (hb : 10 ≤ b) :
    J * (b * ang 0 p q) - (2 * π * K * ((b ^ 2 * ang 0 p q - crs p q) / 2 + √3 / 2 * (b * ang 0 p q) - √3 -
      t ‖q - p‖) + 10 * J * ang 0 p q) ≤ ∫ α in (0 : ℝ)..(2 * π), Psi α b p q := by
  have b0 : 0 < b := by linarith
  have N0 : 0 < crs p q := by linarith [L.left hb]
  -- the places of the leaf
  have near : ∀ x ∈ Set.Icc (0 : ℝ) 1, b - 2 ≤ ‖on p q x‖ ∧ ‖on p q x‖ ≤ b := by
    intro x hx
    have re : (on p q x).re = p.re + x * (q.re - p.re) := by simp [on]
    have im : (on p q x).im = p.im + x * (q.im - p.im) := by simp [on]
    constructor
    · have := L.near hb (L.seg hx.1 hx.2 re im)
      rw [nsq_eq] at this; exact le_of_sq_le_sq this (norm_nonneg _)
    · have e : nsq (on p q x) = (1 - x) * nsq p + x * nsq q - x * (1 - x) * nsq (q - p) := by
        simp only [nsq, Complex.sub_re, Complex.sub_im, re, im]; ring
      have h1 : nsq (on p q x) ≤ b ^ 2 := by
        have a1 := mul_le_mul_of_nonneg_left L.hp (by linarith [hx.2] : 0 ≤ 1 - x)
        have a2 := mul_le_mul_of_nonneg_left L.hq hx.1
        have a3 : 0 ≤ x * (1 - x) * nsq (q - p) :=
          mul_nonneg (mul_nonneg hx.1 (by linarith [hx.2])) (nsq_nonneg _)
        rw [e]; linarith
      rw [nsq_eq] at h1; exact le_of_sq_le_sq h1 b0.le
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = ‖on p q (1 / 2)‖ := ⟨_, rfl⟩
  obtain ⟨m1, m2⟩ := near (1 / 2) ⟨by norm_num, by norm_num⟩
  rw [← hμ] at m1 m2
  have μ0 : 0 < μ := by linarith
  obtain ⟨l, hl⟩ : ∃ l, l = ‖q - p‖ := ⟨_, rfl⟩
  have l2 : 2 ≤ l := by have := L.long; rw [nsq_eq, ← hl] at this; nlinarith [norm_nonneg (q - p)]
  have l4 : l < 4 := by have := L.short; rw [nsq_eq, ← hl] at this; nlinarith [norm_nonneg (q - p)]
  have l0 : 0 < l := by linarith
  have lsq : nsq (q - p) = l ^ 2 := by rw [nsq_eq, hl]
  obtain ⟨M, hM⟩ : ∃ M, M = (nsq q - nsq p) / 2 := ⟨_, rfl⟩
  have μsq : nsq (on p q (1 / 2)) = μ ^ 2 := by rw [nsq_eq, hμ]
  have dM : ∀ x : ℝ, dt p (q - p) + x * nsq (q - p) = M + (x - 1 / 2) * l ^ 2 := by
    intro x; rw [← lsq, hM]; simp only [dt, nsq, Complex.sub_re, Complex.sub_im]; ring
  have hNM : crs p q ^ 2 + M ^ 2 = μ ^ 2 * l ^ 2 := by
    have := nsq_on p q (1 / 2)
    rw [μsq, dM, lsq] at this; rw [this]; ring
  obtain ⟨w, hw⟩ : ∃ w, w = crs p q / μ := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = |M| / μ := ⟨_, rfl⟩
  have hwμ : w * μ = crs p q := by rw [hw]; field_simp
  have huμ : u * μ = |M| := by rw [hu]; field_simp
  have w0 : 0 < w := by rw [hw]; positivity
  have u0 : 0 ≤ u := by rw [hu]; positivity
  have hwu : w ^ 2 + u ^ 2 = l ^ 2 := by
    have : (w ^ 2 + u ^ 2) * μ ^ 2 = l ^ 2 * μ ^ 2 := by
      have : (w * μ) ^ 2 + (u * μ) ^ 2 = μ ^ 2 * l ^ 2 := by rw [hwμ, huμ, sq_abs, hNM]
      linarith
    exact mul_right_cancel₀ (by positivity) this
  have ends : nsq q = μ ^ 2 + M + l ^ 2 / 4 ∧ nsq p = μ ^ 2 - M + l ^ 2 / 4 := by
    rw [← μsq, ← lsq, hM]
    constructor <;> simp only [nsq, on, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] <;> ring
  have hE : μ ^ 2 + u * μ + l ^ 2 / 4 ≤ b ^ 2 := by
    rw [huμ]
    have h1 := L.hp
    have h2 := L.hq
    rw [ends.2] at h1
    rw [ends.1] at h2
    rcases abs_cases M with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith
  have hψ : ang 0 p q = arctan (w * μ / (μ ^ 2 - l ^ 2 / 4)) := by
    have e : dt p q = μ ^ 2 - l ^ 2 / 4 := by
      rw [← μsq, ← lsq]
      simp only [nsq, dt, on, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring
    rw [hwμ, ← e]; exact ang_arctan (by rw [e]; nlinarith)
  -- the tilt at each place
  have base : ∀ g : ℝ → ℝ, Continuous g → (∀ x ∈ Set.Icc (0 : ℝ) 1,
      4 * l * d6 (arctan ((M + (x - 1 / 2) * l ^ 2) / crs p q)) ≤ g x) →
      J * (b * ang 0 p q) - (J + 4) * ((b ^ 2 * ang 0 p q - crs p q) / (2 * (b - 1))) - ∫ x in (0 : ℝ)..1, g x ≤
        ∫ α in (0 : ℝ)..(2 * π), Psi α b p q := by
    intro g hg h
    refine leaf_main (by linarith) N0 near hg fun x hx => ?_
    rw [dM, ← hl]; exact h x hx
  rw [← hl]
  have cabs : Continuous fun x : ℝ => |x - 1 / 2| := by fun_prop
  rcases le_total u (√3 * w) with h | h
  · -- at most 60 degrees
    have F := flat_num hb (by linarith) m2 w0 u0 hwu l2 l4 h hE hψ
    rw [hwμ] at F
    obtain ⟨C, hC⟩ : ∃ C, C = crs p q / (b - 2) ^ 2 := ⟨_, rfl⟩
    have C0 : 0 ≤ C := by rw [hC]; positivity
    have B := base (fun x => 4 * l * d6 (arctan (u / w)) + 4 * l * C * |x - 1 / 2|)
      (continuous_const.add (cabs.const_mul _)) (fun x hx => by
        have mv := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := fun x => arctan ((dt p (q - p) + x * nsq (q - p)) / crs p q))
          (f' := fun x => crs p q / nsq (on p q x)) (C := C) (x := 1 / 2) (y := x)
          (fun x _ => (psi_deriv N0 x).hasDerivWithinAt) (fun x hx => by
            have n1 := (near x hx).1
            have n2 : (b - 2) ^ 2 ≤ nsq (on p q x) := by
              rw [nsq_eq]; exact pow_le_pow_left₀ (by linarith) n1 2
            rw [norm_of_nonneg (div_nonneg N0.le (nsq_nonneg _)), hC]
            exact div_le_div_of_nonneg_left N0.le (pow_pos (by linarith) 2) n2)
          ⟨by norm_num, by norm_num⟩ hx
        simp only [dM, sub_self, zero_mul, add_zero, norm_eq_abs] at mv
        have h1 := d6_add (arctan (M / crs p q))
          (arctan ((M + (x - 1 / 2) * l ^ 2) / crs p q) - arctan (M / crs p q))
        rw [add_sub_cancel] at h1
        have h2 := d6_le_abs (arctan ((M + (x - 1 / 2) * l ^ 2) / crs p q) - arctan (M / crs p q))
        have h3 : d6 (arctan (M / crs p q)) = d6 (arctan (u / w)) := by
          rw [d6_arctan_abs, abs_div, abs_of_pos N0, ← huμ, ← hwμ]; congr 2; field_simp
        have h4 : d6 (arctan ((M + (x - 1 / 2) * l ^ 2) / crs p q)) ≤ d6 (arctan (u / w)) + C * |x - 1 / 2| := by
          linarith
        have := mul_le_mul_of_nonneg_left h4 (by linarith : 0 ≤ 4 * l)
        linarith)
    have I : ∫ x in (0 : ℝ)..1, (4 * l * d6 (arctan (u / w)) + 4 * l * C * |x - 1 / 2|) =
        4 * l * d6 (arctan (u / w)) + l * crs p q / (b - 2) ^ 2 := by
      rw [intervalIntegral.integral_add (ci continuous_const _ _) (ci (cabs.const_mul _) _ _),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul, int_abs, hC, sub_zero, one_smul]
      ring
    rw [I] at B
    linarith
  · -- at least 60 degrees
    have h' : √3 * crs p q ≤ |M| := by
      have := mul_le_mul_of_nonneg_right h μ0.le
      rwa [huμ, mul_assoc, hwμ] at this
    rw [huμ] at hE
    rw [hwμ] at hψ
    exact steep_case hb (by linarith) N0 l2 l4 hNM h' (steep_le L N0 l2 lsq μsq hE) hE hψ base

end CirclePacking.Turning
