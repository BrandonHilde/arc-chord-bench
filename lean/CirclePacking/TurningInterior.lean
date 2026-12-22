import CirclePacking.Turning

/-!
# The price of a turned triangle (the interior lemma of `turning/PROOF.md`)

A triangle with sides at least 2 and smallest angle at least 30 degrees has area at least `√3`. This file
proves how much more it must have when its angles differ from 60 degrees: `interior_lemma`.
No computer search is used.

Plan. Scale the shortest side to 2 (`interior_lemma` from `acute_two` and `obtuse_two`). Then compare the
triangle with the isosceles triangle with the same largest angle and two sides equal to 2.
-/

namespace CirclePacking.Turning

open Real

/-- Distance from an angle between 30 and 150 degrees to the nearer of 60 and 120 degrees. -/
noncomputable def dev (x : ℝ) : ℝ := min |x - π / 3| |x - 2 * π / 3|

/-- The amount of area passed across a long side. -/
noncomputable def t (l : ℝ) : ℝ := min (1 / 2) (3 / 4 * max 0 (l - 2 * √2))

/-- `1 / (π K)`. -/
noncomputable def q : ℝ := 1 / (π * K)

lemma K_pos : 0 < K := by unfold K; positivity

lemma q_pos : 0 < q := by unfold q; have := K_pos; positivity

lemma q_mul_pi : q * π = 3 / 2 * (2 - √3) := by
  have h := half_square_tight
  have hK := K_pos
  have h1 : q * π * K = 1 := by unfold q; field_simp
  linear_combination (3 / 2 * (2 - √3)) * h1 - (3 / 2 * (q * π)) * h

lemma s3 : 1.73205 < √3 ∧ √3 < 1.73206 := by
  constructor
  · rw [lt_sqrt (by norm_num)]; norm_num
  · rw [sqrt_lt' (by norm_num)]; norm_num

/-! ### The function `t` -/

lemma t_nonneg (l : ℝ) : 0 ≤ t l := le_min (by norm_num) (by positivity)

lemma t_le_half (l : ℝ) : t l ≤ 1 / 2 := min_le_left _ _

lemma t_eq_zero {l : ℝ} (h : l ≤ 2 * √2) : t l = 0 := by
  unfold t; rw [max_eq_left (by linarith)]; norm_num

lemma t_le_lin {l : ℝ} (h : 2 * √2 ≤ l) : t l ≤ 3 / 4 * (l - 2 * √2) := by
  unfold t; rw [max_eq_right (by linarith)]; exact min_le_right _ _

lemma t_mono {l m : ℝ} (h : l ≤ m) : t l ≤ t m := by
  unfold t; gcongr

lemma t_lip {l e : ℝ} (he : 0 ≤ e) : t (l + e) ≤ t l + 3 / 4 * e := by
  unfold t
  rcases le_total (1 / 2) (3 / 4 * max 0 (l - 2 * √2)) with h | h
  · rw [min_eq_left h]; exact (min_le_left _ _).trans (by linarith)
  · rw [min_eq_right h]
    refine (min_le_right _ _).trans ?_
    have : max 0 (l + e - 2 * √2) ≤ max 0 (l - 2 * √2) + e :=
      max_le (by linarith [le_max_left 0 (l - 2 * √2)]) (by linarith [le_max_right 0 (l - 2 * √2)])
    linarith

lemma t_le_slope {l : ℝ} (h : 2 ≤ l) : t l ≤ 0.335 * (l - 2) := by
  obtain ⟨a, b⟩ := sqrt2_bounds
  rcases le_total l (2 * √2) with h1 | h1
  · rw [t_eq_zero h1]; linarith
  · linarith [t_le_half l, t_le_lin h1]

/-! ### The function `dev` -/

lemma dev_low {x : ℝ} (h : x ≤ π / 3) : dev x = π / 3 - x := by
  have := pi_pos
  unfold dev
  rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), min_eq_left (by linarith)]; ring

lemma dev_mid {x : ℝ} (h : π / 3 ≤ x) (h' : x ≤ π / 2) : dev x = x - π / 3 := by
  have := pi_pos
  unfold dev
  rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith), min_eq_left (by linarith)]

lemma dev_high {x : ℝ} (h : π / 2 ≤ x) (h' : x ≤ 2 * π / 3) : dev x = 2 * π / 3 - x := by
  have := pi_pos
  unfold dev
  rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith), min_eq_right (by linarith)]; ring

/-! ### Chords of the sine -/

lemma sin_chord {u v x : ℝ} (hu : 0 ≤ u) (hu' : u ≤ π) (hv : 0 ≤ v) (hv' : v ≤ π) (x0 : 0 ≤ x)
    (x1 : x ≤ 1) : x * sin v + (1 - x) * sin u ≤ sin (x * v + (1 - x) * u) := by
  simpa using strictConcaveOn_sin_Icc.concaveOn.2 (x := v) (y := u) ⟨hv, hv'⟩ ⟨hu, hu'⟩ x0
    (sub_nonneg.2 x1) (by ring)

lemma sin_ge_mid {x : ℝ} (h : π / 3 ≤ x) (h' : x ≤ 2 * π / 3) : √3 / 2 ≤ sin x := by
  have hp := pi_pos
  rcases le_total x (π / 2) with h1 | h1
  · rw [← sin_pi_div_three]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) h1 h
  · rw [← sin_pi_div_three, ← sin_pi_sub x]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)

/-! ### Triangles with shortest side 2 -/

/-- Angles `A ≥ B ≥ C ≥ 30°` with opposite sides `a, b, 2`. -/
structure Tri (A B C a b : ℝ) : Prop where
  sum : A + B + C = π
  hCB : C ≤ B
  hBA : B ≤ A
  hC : π / 6 ≤ C
  ha : a * sin C = 2 * sin A
  hb : b * sin C = 2 * sin B

/-- `π` times the cost. -/
noncomputable def P (A B C a b : ℝ) : ℝ :=
  (b + 2 - a) * dev A + (2 + a - b) * dev B + (a + b - 2) * dev C

namespace Tri

variable {A B C a b : ℝ} (T : Tri A B C a b)
include T

lemma C_le : C ≤ π / 3 := by linarith [T.sum, T.hCB, T.hBA]
lemma B_le : B ≤ 5 * π / 12 := by linarith [T.sum, T.hBA, T.hC]
lemma A_ge : π / 3 ≤ A := by linarith [T.sum, T.hCB, T.hBA]
lemma A_le : A ≤ 2 * π / 3 := by linarith [T.sum, T.hCB, T.hC]
lemma sinC_pos : 0 < sin C :=
  sin_pos_of_pos_of_lt_pi (by linarith [T.hC, pi_pos]) (by linarith [T.C_le, pi_pos])
lemma sinA_ge : √3 / 2 ≤ sin A := sin_ge_mid T.A_ge T.A_le
lemma A_eq : A = π - (B + C) := by linarith [T.sum]
lemma cosC_le : cos C ≤ √3 / 2 := by
  rw [← cos_pi_div_six]
  exact cos_le_cos_of_nonneg_of_le_pi (by linarith [pi_pos]) (by linarith [T.C_le, pi_pos]) T.hC
lemma cosC_nonneg : 0 ≤ cos C :=
  cos_nonneg_of_mem_Icc ⟨by linarith [T.hC, pi_pos], by linarith [T.C_le, pi_pos]⟩

lemma proj : a = b * cos C + 2 * cos B := by
  have h := T.sinC_pos
  have e : sin A = sin B * cos C + cos B * sin C := by rw [T.A_eq, sin_pi_sub, sin_add]
  refine mul_right_cancel₀ h.ne' ?_
  linear_combination T.ha + 2 * e - cos C * T.hb

lemma area : b * sin A = a * sin B := by
  refine mul_right_cancel₀ T.sinC_pos.ne' ?_
  linear_combination sin A * T.hb - sin B * T.ha

lemma cosrule : a ^ 2 = b ^ 2 + 4 - 4 * b * cos A := by
  have e : cos A = -(cos B * cos C - sin B * sin C) := by rw [T.A_eq, cos_pi_sub, cos_add]
  have h1 := sin_sq_add_cos_sq B
  have h2 := sin_sq_add_cos_sq C
  rw [e, T.proj]
  linear_combination (-(b * sin C - 2 * sin B)) * T.hb + b ^ 2 * h2 + 4 * h1

lemma b_ge : 2 ≤ b := by
  have h : sin C ≤ sin B :=
    sin_le_sin_of_le_of_le_pi_div_two (by linarith [T.hC, pi_pos]) (by linarith [T.B_le, pi_pos]) T.hCB
  by_contra hb
  push Not at hb
  nlinarith [T.sinC_pos, T.hb]

lemma a_ge : b ≤ a := by
  have hp := pi_pos
  have h : sin B ≤ sin A := by
    rcases le_total A (π / 2) with h1 | h1
    · exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [T.hC, T.hCB]) h1 T.hBA
    · rw [← sin_pi_sub A]
      exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [T.hC, T.hCB]) (by linarith)
        (by linarith [T.sum, T.hC])
  by_contra hb
  push Not at hb
  nlinarith [T.sinC_pos, T.hb, T.ha]

/-- Compared with the isosceles triangle, the longest side grows at most `cos C` times as fast as `b`. -/
lemma a_le : a ≤ 4 * sin (A / 2) + (b - 2) * cos C := by
  have e : cos B + cos C = 2 * sin (A / 2) * cos ((B - C) / 2) := by
    rw [cos_add_cos, show (B + C) / 2 = π / 2 - A / 2 by linarith [T.sum], cos_pi_div_two_sub]
  have h1 : 0 ≤ sin (A / 2) := sin_nonneg_of_nonneg_of_le_pi (by linarith [T.A_ge, pi_pos])
    (by linarith [T.A_le, pi_pos])
  have h2 := cos_le_one ((B - C) / 2)
  have h3 := T.proj
  nlinarith

/-- `q (60° - C)` lies between 0 and `(2 - √3)/4`. -/
lemma qC : 0 ≤ q * (π / 3 - C) ∧ q * (π / 3 - C) ≤ (2 - √3) / 4 := by
  have h := q_mul_pi
  have h0 := q_pos
  refine ⟨mul_nonneg h0.le (by linarith [T.C_le]), ?_⟩
  have : q * (π / 3 - C) ≤ q * (π / 6) := by
    apply mul_le_mul_of_nonneg_left _ h0.le; linarith [T.hC]
  linarith

end Tri

/-! ### The isosceles triangles -/

/-- Sides `2, 2` with a sharp top angle `A`. Equality at 60 and at 90 degrees. -/
lemma iso_acute {A : ℝ} (h : π / 3 ≤ A) (h' : A ≤ π / 2) :
    √3 + 4 * (q * (A - π / 3)) ≤ 2 * sin A := by
  have hp := pi_pos
  obtain ⟨x, hx⟩ : ∃ x, x = 6 * (A - π / 3) / π := ⟨_, rfl⟩
  have hA : A - π / 3 = π / 6 * x := by rw [hx]; field_simp
  have x0 : 0 ≤ x := by rw [hx]; exact div_nonneg (by linarith) hp.le
  have x1 : x ≤ 1 := by rw [hx, div_le_one hp]; linarith
  have s := sin_chord (u := π / 3) (v := π / 2) (by positivity) (by linarith) (by positivity)
    (by linarith) x0 x1
  rw [show x * (π / 2) + (1 - x) * (π / 3) = A by linear_combination -hA, sin_pi_div_two,
    sin_pi_div_three] at s
  have e : q * (A - π / 3) = x * (2 - √3) / 4 := by
    rw [hA]; linear_combination x / 6 * q_mul_pi
  rw [e]; linarith

/-- Sides `2, 2` with an obtuse top angle `A`. -/
lemma iso_obtuse {A : ℝ} (h : π / 2 ≤ A) (h' : A ≤ 2 * π / 3) :
    √3 + q * (4 * (2 * π / 3 - A) + 4 * sin (A / 2) * (2 * A - π)) ≤
        2 * sin A + t (4 * sin (A / 2)) ∧
      q * (4 * (2 * π / 3 - A) + 4 * sin (A / 2) * (2 * A - π)) ≤ √3 * (2 - √3) := by
  have hp := pi_pos
  obtain ⟨r1, r2⟩ := s3
  obtain ⟨w1, w2⟩ := sqrt2_bounds
  have hs := sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  obtain ⟨x, hx⟩ : ∃ x, x = 6 * (A - π / 2) / π := ⟨_, rfl⟩
  have hA : A - π / 2 = π / 6 * x := by rw [hx]; field_simp
  have x0 : 0 ≤ x := by rw [hx]; exact div_nonneg (by linarith) hp.le
  have x1 : x ≤ 1 := by rw [hx, div_le_one hp]; linarith
  have s := sin_chord (u := π / 2) (v := π - π / 3) (by positivity) (by linarith) (by linarith)
    (by linarith) x0 x1
  rw [show x * (π - π / 3) + (1 - x) * (π / 2) = A by linear_combination -hA, sin_pi_div_two,
    sin_pi_sub, sin_pi_div_three] at s
  have c := sin_chord (u := π / 4) (v := π / 3) (by positivity) (by linarith) (by positivity)
    (by linarith) x0 x1
  rw [show x * (π / 3) + (1 - x) * (π / 4) = A / 2 by linear_combination -(1 / 2 : ℝ) * hA,
    sin_pi_div_four, sin_pi_div_three] at c
  have m : sin (A / 2) ≤ √3 / 2 := by
    rw [← sin_pi_div_three]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have e : q * (4 * (2 * π / 3 - A) + 4 * sin (A / 2) * (2 * A - π)) =
      (2 - √3) * ((1 - x) + 2 * sin (A / 2) * x) := by
    have hA' : A = π / 2 + π / 6 * x := by linarith
    generalize sin (A / 2) = y
    rw [hA']; linear_combination (2 / 3 * (1 - x) + 4 / 3 * y * x) * q_mul_pi
  have hy : 2 * sin (A / 2) * x ≤ √3 * x := by nlinarith
  rw [e]
  have ht : (2 - √3) * (√3 * x) ≤ t (4 * sin (A / 2)) := by
    refine le_min (by nlinarith) ?_
    have := le_max_right 0 (4 * sin (A / 2) - 2 * √2)
    nlinarith
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hy (show 0 ≤ 2 - √3 by linarith)]
  · nlinarith [mul_le_mul_of_nonneg_left hy (show 0 ≤ 2 - √3 by linarith)]

lemma q_le : q ≤ 0.128 := by
  have h := q_mul_pi
  obtain ⟨r1, r2⟩ := s3
  nlinarith [pi_gt_d4, q_pos]

namespace Tri

variable {A B C a b : ℝ} (T : Tri A B C a b)
include T

/-- When `b ≥ 2√2` and the triangle is sharp, its area is nearly `b`. -/
lemma area_ge (hA : A ≤ π / 2) (hb : 2 * √2 ≤ b) : b - 0.183 ≤ b * sin A := by
  obtain ⟨w1, w2⟩ := sqrt2_bounds
  have c0 : 0 ≤ cos A := cos_nonneg_of_mem_Icc ⟨by linarith [T.A_ge, pi_pos], hA⟩
  have h1 := T.cosrule
  have h2 := T.a_ge
  have h3 : b * cos A ≤ 1 := by nlinarith
  have h4 := sin_sq_add_cos_sq A
  have h5 := T.sinA_ge
  have h6 : 0 ≤ b * cos A := mul_nonneg (by linarith) c0
  have h7 : (b * sin A) ^ 2 = b ^ 2 - (b * cos A) ^ 2 := by linear_combination b ^ 2 * h4
  have h8 : 0 ≤ b * sin A := mul_nonneg (by linarith) (by linarith [sqrt_nonneg 3])
  nlinarith

/-- Sharp triangles whose middle angle is at most 60 degrees. -/
lemma acute_low (hA : A ≤ π / 2) (hB : B ≤ π / 3) :
    √3 + q * P A B C a b + t a + t b ≤ b * sin A ∧
      q * P A B C a b + 3 / 4 * (a + b) ≤ 2 * (b * sin A) := by
  have hp := pi_pos
  obtain ⟨r1, r2⟩ := s3
  obtain ⟨w1, w2⟩ := sqrt2_bounds
  have b2 := T.b_ge
  have ab := T.a_ge
  have sA := T.sinA_ge
  have cC := T.cosC_le
  have cC0 := T.cosC_nonneg
  have al := T.a_le
  obtain ⟨c0, c1⟩ := T.qC
  have I := iso_acute T.A_ge hA
  have q0 := q_pos
  have e : q * P A B C a b = 4 * (q * (A - π / 3)) + 2 * (b - 2) * (q * (π / 3 - C)) := by
    rw [P, dev_mid T.A_ge hA, dev_low hB, dev_low T.C_le]
    linear_combination q * (b - 2 - a) * T.sum
  have h1 : (b - 2) * (q * (π / 3 - C)) ≤ (b - 2) * ((2 - √3) / 4) :=
    mul_le_mul_of_nonneg_left c1 (by linarith)
  have h2 : (b - 2) * (√3 / 2) ≤ (b - 2) * sin A := mul_le_mul_of_nonneg_left sA (by linarith)
  have h3 : (b - 2) * cos C ≤ (b - 2) * (√3 / 2) := mul_le_mul_of_nonneg_left cC (by linarith)
  have s0 : 0 ≤ sin (A / 2) := sin_nonneg_of_nonneg_of_le_pi (by linarith [T.A_ge]) (by linarith)
  have s1 : sin (A / 2) ≤ √2 / 2 := by
    rw [← sin_pi_div_four]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [T.A_ge]) (by linarith) (by linarith)
  have s2 : √2 / 2 ≤ cos (A / 2) := by
    rw [← cos_pi_div_four]
    exact cos_le_cos_of_nonneg_of_le_pi (by linarith [T.A_ge]) (by linarith) (by linarith)
  have s3' : sin A = 2 * sin (A / 2) * cos (A / 2) := by rw [← sin_two_mul]; ring_nf
  rw [e]
  constructor
  · rcases le_total b (2 * √2) with hb | hb
    · rw [t_eq_zero hb]
      rcases le_total a (2 * √2) with ha | ha
      · rw [t_eq_zero ha]; nlinarith
      · have := t_le_lin ha
        nlinarith
    · have g := T.area_ge hA hb
      have i1 : 4 * (q * (A - π / 3)) ≤ 2 - √3 := by
        have := q_mul_pi
        have : q * (A - π / 3) ≤ q * (π / 6) := mul_le_mul_of_nonneg_left (by linarith) q0.le
        linarith
      have j1 := t_le_half a
      have j2 := t_le_half b
      have j3 := t_le_lin hb
      rcases le_total b 3.3 with hb3 | hb3 <;> nlinarith
  · have k : 2 * √2 * sin (A / 2) ≤ 2 * sin A := by rw [s3']; nlinarith
    nlinarith

set_option maxHeartbeats 1000000 in
/-- Sharp triangles whose middle angle is at least 60 degrees. -/
lemma acute_high (hA : A ≤ π / 2) (hB : π / 3 ≤ B) :
    √3 + q * P A B C a b + t a + t b ≤ b * sin A ∧
      q * P A B C a b + 3 / 4 * (a + b) ≤ 2 * (b * sin A) := by
  have hp := pi_pos
  obtain ⟨r1, r2⟩ := s3
  obtain ⟨w1, w2⟩ := sqrt2_bounds
  have b2 := T.b_ge
  have ab := T.a_ge
  have sA := T.sinA_ge
  have cC := T.cosC_le
  have cC0 := T.cosC_nonneg
  have al := T.a_le
  obtain ⟨c0, c1⟩ := T.qC
  have q0 := q_pos
  have e : q * P A B C a b = 2 * b * (q * (A - π / 3)) + 2 * a * (q * (B - π / 3)) := by
    rw [P, dev_mid T.A_ge hA, dev_mid hB (by linarith [T.B_le]), dev_low T.C_le]
    linear_combination q * (2 - a - b) * T.sum
  have xs : q * (A - π / 3) + q * (B - π / 3) = q * (π / 3 - C) := by
    linear_combination q * T.sum
  have xA : 0 ≤ q * (A - π / 3) := mul_nonneg q0.le (by linarith [T.A_ge])
  have xB : 0 ≤ q * (B - π / 3) := mul_nonneg q0.le (by linarith)
  have xBA : q * (B - π / 3) ≤ q * (A - π / 3) :=
    mul_le_mul_of_nonneg_left (by linarith [T.hBA]) q0.le
  have sB : √3 / 2 ≤ sin B := sin_ge_mid hB (by linarith [T.B_le])
  have g1 : a * (√3 / 2) ≤ b * sin A := by
    rw [T.area]; exact mul_le_mul_of_nonneg_left sB (by linarith)
  have g2 : q * P A B C a b ≤ 2 * a * (q * (π / 3 - C)) := by
    rw [e, ← xs]; nlinarith
  have g3 : a * (q * (π / 3 - C)) ≤ a * ((2 - √3) / 4) := mul_le_mul_of_nonneg_left c1 (by linarith)
  refine ⟨?_, by nlinarith⟩
  rcases le_total a (2 * √2) with ha | ha
  · rw [t_eq_zero ha, t_eq_zero (ab.trans ha)]
    -- the longest side exceeds 2 in proportion to `60° - C`
    have x0 : 0 ≤ π / 3 - C := by linarith [T.C_le]
    have x1 : π / 3 - C ≤ 0.53 := by linarith [T.hC, pi_lt_d2]
    have sx : 0.9 * (π / 3 - C) ≤ sin (π / 3 - C) := by
      rcases x0.eq_or_lt with h | h
      · rw [← h]; simp
      · have := sin_gt_sub_cube h
        nlinarith [mul_nonneg x0 (sub_nonneg.2 x1), mul_nonneg x0 (mul_nonneg x0 (sub_nonneg.2 x1))]
    have sC : sin C ≤ √3 / 2 - 1 / 2 * sin (π / 3 - C) := by
      have h : sin C = sin (π / 3 - (π / 3 - C)) := by ring_nf
      rw [h, sin_sub, sin_pi_div_three, cos_pi_div_three]
      nlinarith [cos_le_one (π / 3 - C)]
    have h1 := T.ha
    have h2 : a * sin C ≤ a * (√3 / 2 - 0.45 * (π / 3 - C)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h3 : a * (q * (π / 3 - C)) ≤ a * (0.128 * (π / 3 - C)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right q_le x0) (by linarith)
    have h4 : 0 ≤ a * (π / 3 - C) := mul_nonneg (by linarith) x0
    nlinarith
  · have ta := t_le_lin ha
    have ra : a * 1.73205 ≤ a * √3 := mul_le_mul_of_nonneg_left r1.le (by linarith)
    have rb : b * 1.73205 ≤ b * √3 := mul_le_mul_of_nonneg_left r1.le (by linarith)
    rcases le_total b (2 * √2) with hb | hb
    · rw [t_eq_zero hb]
      have h1 : (b - 2) * cos C ≤ (b - 2) * 1 :=
        mul_le_mul_of_nonneg_left (cos_le_one C) (by linarith)
      have h2 := sin_le_one (A / 2)
      linarith
    · have g := T.area_ge hA hb
      have d1 : (a - b) * (a + b) ≤ 4 := by
        have c0 : 0 ≤ cos A := cos_nonneg_of_mem_Icc ⟨by linarith [T.A_ge], hA⟩
        have h1 := T.cosrule
        have h2 : 0 ≤ b * cos A := mul_nonneg (by linarith) c0
        linarith
      have d0 : a - b ≤ 0.708 := by
        by_contra h
        push Not at h
        have := mul_lt_mul'' h (show 5.65 < a + b by linarith) (by norm_num) (by norm_num)
        linarith
      have g4 : q * P A B C a b ≤ 2 * (b * ((2 - √3) / 4)) + 0.0475 := by
        have m0 : b * (q * (A - π / 3)) + b * (q * (B - π / 3)) = b * (q * (π / 3 - C)) := by
          rw [← mul_add, xs]
        have m1 : b * (q * (π / 3 - C)) ≤ b * ((2 - √3) / 4) :=
          mul_le_mul_of_nonneg_left c1 (by linarith)
        have m2 : (a - b) * (q * (B - π / 3)) ≤ 0.708 * (q * (B - π / 3)) :=
          mul_le_mul_of_nonneg_right d0 xB
        have m3 : q * (B - π / 3) ≤ 0.0335 := by linarith
        have m4 : q * P A B C a b = 2 * (b * (q * (A - π / 3)) + b * (q * (B - π / 3))) +
          2 * ((a - b) * (q * (B - π / 3))) := by rw [e]; ring
        linarith
      have j1 := t_le_half a
      have j2 := t_le_half b
      have j3 := t_le_lin hb
      rcases le_total b 3.1 with hb3 | hb3
      · linarith
      · linarith

theorem acute_two (hA : A ≤ π / 2) :
    √3 + q * P A B C a b + t a + t b ≤ b * sin A ∧
      q * P A B C a b + 3 / 4 * (a + b) ≤ 2 * (b * sin A) := by
  rcases le_total B (π / 3) with hB | hB
  · exact T.acute_low hA hB
  · exact T.acute_high hA hB

theorem obtuse_two (hA : π / 2 ≤ A) :
    √3 + q * P A B C a b + t b ≤ b * sin A + t a ∧
      q * P A B C a b + 3 / 4 * b ≤ 2 * (b * sin A) := by
  have hp := pi_pos
  obtain ⟨r1, r2⟩ := s3
  have b2 := T.b_ge
  have sA := T.sinA_ge
  have cC := T.cosC_le
  have al := T.a_le
  obtain ⟨c0, c1⟩ := T.qC
  have q0 := q_pos
  obtain ⟨I1, I2⟩ := iso_obtuse hA T.A_le
  have hB : B ≤ π / 3 := by linarith [T.sum, T.hC]
  have s0 : 0 ≤ sin (A / 2) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [T.A_le])
  have a0 : 4 * sin (A / 2) ≤ a := by
    have h1 := T.cosrule
    have h2 : cos A = 1 - 2 * sin (A / 2) ^ 2 := by
      have k1 := cos_two_mul (A / 2)
      have k2 := sin_sq_add_cos_sq (A / 2)
      rw [show 2 * (A / 2) = A by ring] at k1
      linarith
    have h3 : cos A ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le hA (by linarith [T.A_le])
    have h4 := T.a_ge
    nlinarith
  have tm := t_mono a0
  have a1 : a - 4 * sin (A / 2) ≤ b - 2 := by nlinarith
  have e : P A B C a b = 4 * (2 * π / 3 - A) + a * (2 * A - π) +
      (b - 2) * (2 * π / 3 - A + B - C) := by
    rw [P, dev_high hA T.A_le, dev_low hB, dev_low T.C_le]
    linear_combination (-a) * T.sum
  have e1 : P A B C a b ≤ (4 * (2 * π / 3 - A) + 4 * sin (A / 2) * (2 * A - π)) +
      2 * (b - 2) * (π / 3 - C) := by
    rw [e]
    have h1 := mul_le_mul_of_nonneg_right a1 (show 0 ≤ 2 * A - π by linarith)
    have h2 : (b - 2) * (2 * A - π) + (b - 2) * (2 * π / 3 - A + B - C) =
        2 * (b - 2) * (π / 3 - C) := by linear_combination (b - 2) * T.sum
    linarith
  have e2 := mul_le_mul_of_nonneg_left e1 q0.le
  have h1 : (b - 2) * (q * (π / 3 - C)) ≤ (b - 2) * ((2 - √3) / 4) :=
    mul_le_mul_of_nonneg_left c1 (by linarith)
  have h2 : (b - 2) * (√3 / 2) ≤ (b - 2) * sin A := mul_le_mul_of_nonneg_left sA (by linarith)
  have h3 := t_le_slope b2
  constructor
  · nlinarith
  · nlinarith [sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

end Tri

/-! ### Any size -/

/-- The cost of a triangle with sides `a, b, c` opposite the angles `A, B, C`. -/
noncomputable def cost (A B C a b c : ℝ) : ℝ :=
  ((b + c - a) * dev A + (c + a - b) * dev B + (a + b - c) * dev C) / π

/-- **The interior lemma.** Angles `A ≥ B ≥ C ≥ 30°`, shortest side `c ≥ 2`. The cost is at most `K` times
the area beyond `√3`, corrected by what is passed across the sides: an obtuse triangle receives
`t a` across its longest side, and every other side pays. -/
theorem interior_lemma {A B C a b c : ℝ} (sum : A + B + C = π) (hCB : C ≤ B) (hBA : B ≤ A)
    (hC : π / 6 ≤ C) (hc : 2 ≤ c) (ha : a * sin C = c * sin A) (hb : b * sin C = c * sin B) :
    cost A B C a b c ≤
      K * (b * c * sin A / 2 - √3 + (if π / 2 < A then t a else -t a) - t b - t c) := by
  have hp := pi_pos
  obtain ⟨w1, w2⟩ := sqrt2_bounds
  obtain ⟨r1, r2⟩ := s3
  obtain ⟨e, he⟩ : ∃ e, e = c / 2 - 1 := ⟨_, rfl⟩
  have e0 : 0 ≤ e := by linarith
  have hc' : c = 2 * (1 + e) := by linarith
  have l0 : (1 + e) ≠ 0 := by positivity
  obtain ⟨a', ha'⟩ : ∃ a', a = a' * (1 + e) := ⟨a / (1 + e), by field_simp⟩
  obtain ⟨b', hb'⟩ : ∃ b', b = b' * (1 + e) := ⟨b / (1 + e), by field_simp⟩
  have T : Tri A B C a' b' := by
    refine ⟨sum, hCB, hBA, hC, ?_, ?_⟩
    · refine mul_right_cancel₀ l0 ?_
      rw [ha', hc'] at ha; linear_combination ha
    · refine mul_right_cancel₀ l0 ?_
      rw [hb', hc'] at hb; linear_combination hb
  have b2 := T.b_ge
  have ab := T.a_ge
  have sA := T.sinA_ge
  have ar : √3 ≤ b' * sin A := by nlinarith
  have ta : t a ≤ t a' + 3 / 4 * (e * a') := by
    have := t_lip (l := a') (e := e * a') (mul_nonneg e0 (by linarith))
    rwa [show a' + e * a' = a by rw [ha']; ring] at this
  have ta' : t a' ≤ t a := t_mono (by rw [ha']; nlinarith)
  have tb : t b ≤ t b' + 3 / 4 * (e * b') := by
    have := t_lip (l := b') (e := e * b') (mul_nonneg e0 (by linarith))
    rwa [show b' + e * b' = b by rw [hb']; ring] at this
  -- what the shortest side pays is covered by the growth of the area
  have tc : t c ≤ e ^ 2 * (b' * sin A) := by
    have h1 : e ^ 2 * √3 ≤ e ^ 2 * (b' * sin A) := mul_le_mul_of_nonneg_left ar (sq_nonneg e)
    rcases le_total c (2 * √2) with h | h
    · rw [t_eq_zero h]; exact (mul_nonneg (sq_nonneg e) (sqrt_nonneg 3)).trans h1
    · have h2 := t_le_lin h
      have h3 : e ^ 2 * 1.73205 ≤ e ^ 2 * √3 := mul_le_mul_of_nonneg_left r1.le (sq_nonneg e)
      linarith [sq_nonneg (e - 0.4331)]
  have hcost : cost A B C a b c = (1 + e) * (P A B C a' b' / π) := by
    unfold cost P; rw [ha', hb', hc']; ring
  have hq : P A B C a' b' / π = K * (q * P A B C a' b') := by
    have hK := K_pos
    unfold q; field_simp
  have harea : b * c * sin A / 2 = (1 + e) ^ 2 * (b' * sin A) := by rw [hb', hc']; ring
  rw [hcost, hq, harea, show (1 + e) * (K * (q * P A B C a' b')) =
    K * ((1 + e) * (q * P A B C a' b')) by ring]
  refine mul_le_mul_of_nonneg_left ?_ K_pos.le
  split_ifs with h
  · obtain ⟨m1, m2⟩ := T.obtuse_two h.le
    have := mul_le_mul_of_nonneg_left m2 e0
    linarith
  · obtain ⟨m1, m2⟩ := T.acute_two (not_lt.1 h)
    have := mul_le_mul_of_nonneg_left m2 e0
    linarith

end CirclePacking.Turning
