import CirclePacking.TurningWaste

/-!
# The interior lemma for the good triangles

* `interior_sym`: `interior_lemma` without an order on the angles;
* `Flag.price`: the same for a good triangle of a set with distances at least 2;
* `transfer`: what is passed across long sides is paid, except at the leaves;
* `Flag.angle_ge`, `degree_le`: angles are at least 30 degrees, so at most 12 good triangles meet at a point.
-/

namespace CirclePacking.Turning

open Real Finset

/-- What a triangle receives (obtuse angle) or pays (otherwise) at the side `a` opposite the angle `A`. -/
noncomputable def pass (A a : ℝ) : ℝ := if π / 2 < A then t a else -t a

/-- Sum over the corners of (adjacent sides minus opposite side) times misalignment of the angle. -/
noncomputable def corners (A B C a b c : ℝ) : ℝ :=
  (b + c - a) * d6 A + (c + a - b) * d6 B + (a + b - c) * d6 C

lemma d6_le_dev (x : ℝ) : d6 x ≤ dev x := by
  have h1 := d6_le x 1
  have h2 := d6_le x 2
  rw [Int.cast_one, one_mul] at h1
  rw [show ((2 : ℤ) : ℝ) * (π / 3) = 2 * π / 3 by push_cast; ring] at h2
  exact le_min h1 h2

/-- The hypotheses on a triangle, symmetric in the corners. -/
structure Tr (A B C a b c D : ℝ) : Prop where
  sum : A + B + C = π
  hA : π / 6 ≤ A
  hB : π / 6 ≤ B
  hC : π / 6 ≤ C
  a2 : 2 ≤ a
  b2 : 2 ≤ b
  c2 : 2 ≤ c
  la : a = D * sin A
  lb : b = D * sin B
  lc : c = D * sin C
  ta : 0 ≤ b + c - a
  tb : 0 ≤ c + a - b
  tc : 0 ≤ a + b - c

/-- The right side of the interior lemma, times `π`. -/
noncomputable def pays (A B C a b c D : ℝ) : ℝ :=
  π * K * (D ^ 2 * (sin A * sin B * sin C) / 2 - √3 + pass A a + pass B b + pass C c)

lemma interior_ordered {A B C a b c D : ℝ} (T : Tr A B C a b c D) (hCB : C ≤ B) (hBA : B ≤ A) :
    corners A B C a b c ≤ pays A B C a b c D := by
  have hp := pi_pos
  have h := interior_lemma (a := a) (b := b) (c := c) T.sum hCB hBA T.hC T.c2
    (by rw [T.la, T.lc]; ring) (by rw [T.lb, T.lc]; ring)
  have s := T.sum
  have hC := T.hC
  have nB : pass B b = -t b := by unfold pass; rw [if_neg (by linarith)]
  have nC : pass C c = -t c := by unfold pass; rw [if_neg (by linarith)]
  have h1 : corners A B C a b c ≤ π * cost A B C a b c := by
    unfold cost corners
    rw [mul_div_cancel₀ _ hp.ne']
    have a1 := mul_le_mul_of_nonneg_left (d6_le_dev A) T.ta
    have a2 := mul_le_mul_of_nonneg_left (d6_le_dev B) T.tb
    have a3 := mul_le_mul_of_nonneg_left (d6_le_dev C) T.tc
    linarith
  refine h1.trans ?_
  have h2 := mul_le_mul_of_nonneg_left h hp.le
  refine h2.trans (le_of_eq ?_)
  have e : b * c * sin A / 2 = D ^ 2 * (sin A * sin B * sin C) / 2 := by rw [T.lb, T.lc]; ring
  rw [pays, nB, nC, e]
  unfold pass
  split_ifs <;> ring

theorem interior_sym {A B C a b c D : ℝ} (T : Tr A B C a b c D) :
    corners A B C a b c ≤ pays A B C a b c D := by
  obtain ⟨s, hA, hB, hC, a2, b2, c2, la, lb, lc, ta, tb, tc⟩ := T
  have key : ∀ A' B' C' a' b' c' : ℝ, Tr A' B' C' a' b' c' D → C' ≤ B' → B' ≤ A' →
      corners A' B' C' a' b' c' = corners A B C a b c → pays A' B' C' a' b' c' D = pays A B C a b c D →
      corners A B C a b c ≤ pays A B C a b c D := by
    intro A' B' C' a' b' c' T' h1 h2 e1 e2
    rw [← e1, ← e2]; exact interior_ordered T' h1 h2
  rcases le_total A B with h1 | h1 <;> rcases le_total B C with h2 | h2 <;> rcases le_total A C with h3 | h3
  · exact key C B A c b a ⟨by linarith, hC, hB, hA, c2, b2, a2, lc, lb, la, by linarith, by linarith, by linarith⟩
      h1 h2 (by unfold corners; ring) (by unfold pays; ring)
  · exact key C B A c b a ⟨by linarith, hC, hB, hA, c2, b2, a2, lc, lb, la, by linarith, by linarith, by linarith⟩
      h1 h2 (by unfold corners; ring) (by unfold pays; ring)
  · exact key B C A b c a ⟨by linarith, hB, hC, hA, b2, c2, a2, lb, lc, la, by linarith, by linarith, by linarith⟩
      h3 h2 (by unfold corners; ring) (by unfold pays; ring)
  · exact key B A C b a c ⟨by linarith, hB, hA, hC, b2, a2, c2, lb, la, lc, by linarith, by linarith, by linarith⟩
      h3 h1 (by unfold corners; ring) (by unfold pays; ring)
  · exact key C A B c a b ⟨by linarith, hC, hA, hB, c2, a2, b2, lc, la, lb, by linarith, by linarith, by linarith⟩
      h1 h3 (by unfold corners; ring) (by unfold pays; ring)
  · exact key A C B a c b ⟨by linarith, hA, hC, hB, a2, c2, b2, la, lc, lb, by linarith, by linarith, by linarith⟩
      h2 h3 (by unfold corners; ring) (by unfold pays; ring)
  · exact key A B C a b c ⟨s, hA, hB, hC, a2, b2, c2, la, lb, lc, ta, tb, tc⟩ h2 h1 rfl rfl
  · exact key A B C a b c ⟨s, hA, hB, hC, a2, b2, c2, la, lb, lc, ta, tb, tc⟩ h2 h1 rfl rfl

/-! ### Good triangles -/

lemma ang_sin (p x y : ℂ) : ‖x - p‖ * ‖y - p‖ * sin (ang p x y) = crs (x - p) (y - p) := by
  have := Complex.norm_mul_sin_arg ((y - p) * (starRingEnd ℂ) (x - p))
  rw [mul_conj_im, norm_mul, RCLike.norm_conj] at this
  rw [← this, ang]; ring

lemma ang_obtuse {p x y : ℂ} (h : 0 < crs (x - p) (y - p)) : π / 2 < ang p x y ↔ dt (x - p) (y - p) < 0 := by
  have h1 := ang_pos h
  have h2 : |ang p x y| ≤ π / 2 ↔ 0 ≤ dt (x - p) (y - p) := by
    rw [← mul_conj_re]; exact Complex.abs_arg_le_pi_div_two_iff
  rw [abs_of_pos h1.1] at h2
  rw [← not_le, h2, not_le]

lemma four_le {a b : ℂ} (h : 4 ≤ nsq (a - b)) : 2 ≤ ‖a - b‖ := two_le_norm.2 h

/-- Three times the area times two: the cross product of a flag at its three corners. -/
lemma crs_rot (x y w : ℂ) : crs (w - y) (x - y) = crs (y - x) (w - x) ∧
    crs (x - w) (y - w) = crs (y - x) (w - x) := by
  constructor <;> simp only [crs, Complex.sub_re, Complex.sub_im] <;> ring

section

variable {X : Finset ℂ} {x y w : ℂ}

lemma Flag.sides_ge (h : Flag X x y w) (sep : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → 4 ≤ nsq (x - y)) :
    2 ≤ ‖w - y‖ ∧ 2 ≤ ‖x - w‖ ∧ 2 ≤ ‖y - x‖ :=
  ⟨four_le (sep w h.2.2.1 y h.2.1 h.rot.ne), four_le (sep x h.1 w h.2.2.1 h.rot.rot.ne),
    four_le (sep y h.2.1 x h.1 h.ne)⟩

/-- The law of sines, with the diameter `D < 4` of the circle. -/
lemma Flag.sines (h : Flag X x y w) : ∃ D : ℝ, 0 < D ∧ D < 4 ∧ ‖w - y‖ = D * sin (ang x y w) ∧
    ‖x - w‖ = D * sin (ang y w x) ∧ ‖y - x‖ = D * sin (ang w x y) ∧
    D ^ 2 * (sin (ang x y w) * sin (ang y w x) * sin (ang w x y)) = crs (y - x) (w - x) := by
  have S0 := h.2.2.2.1
  obtain ⟨e1, e2⟩ := crs_rot x y w
  have a0 : 0 < ‖w - y‖ := norm_pos_iff.2 (sub_ne_zero.2 h.rot.ne)
  have b0 : 0 < ‖x - w‖ := norm_pos_iff.2 (sub_ne_zero.2 h.rot.rot.ne)
  have c0 : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 h.ne)
  have s1 := ang_sin x y w
  have s2 := ang_sin y w x
  have s3 := ang_sin w x y
  rw [e1] at s2
  rw [e2] at s3
  rw [norm_sub_rev w x] at s1
  rw [norm_sub_rev x y] at s2
  rw [norm_sub_rev y w] at s3
  obtain ⟨S, hS⟩ : ∃ S, S = crs (y - x) (w - x) := ⟨_, rfl⟩
  rw [← hS] at S0 s1 s2 s3 ⊢
  -- the circle
  obtain ⟨s, h1, h2, _⟩ := h.param
  rw [← hS] at h1
  have h3 : ‖w - y‖ ^ 2 * ‖x - w‖ ^ 2 = dt (w - x) (w - y) ^ 2 + S ^ 2 := by
    rw [← nsq_eq, ← nsq_eq, hS]; simp only [nsq, dt, crs, Complex.sub_re, Complex.sub_im]; ring
  have h4 : (‖w - y‖ * ‖x - w‖ * ‖y - x‖) ^ 2 < (4 * S) ^ 2 := by
    have e : dt (w - x) (w - y) = -(2 * s * S) := by linarith
    have : (‖w - y‖ * ‖x - w‖ * ‖y - x‖) ^ 2 = 4 * S ^ 2 * (nsq (y - x) * (1 / 4 + s ^ 2)) := by
      rw [mul_pow, mul_pow, h3, e, nsq_eq]; ring
    rw [this]
    have : 0 < S ^ 2 := by positivity
    nlinarith
  have h5 := lt_of_pow_lt_pow_left₀ 2 (by positivity) h4
  obtain ⟨a, ha⟩ : ∃ a, a = ‖w - y‖ := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = ‖x - w‖ := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = ‖y - x‖ := ⟨_, rfl⟩
  rw [← hb, ← hc] at s1
  rw [← ha, ← hc] at s2
  rw [← ha, ← hb] at s3
  rw [← ha, ← hb, ← hc] at h5 ⊢
  rw [← ha] at a0
  rw [← hb] at b0
  rw [← hc] at c0
  have t1 : sin (ang x y w) = S / (c * b) := by rw [eq_div_iff (by positivity)]; linarith
  have t2 : sin (ang y w x) = S / (a * c) := by rw [eq_div_iff (by positivity)]; linarith
  have t3 : sin (ang w x y) = S / (b * a) := by rw [eq_div_iff (by positivity)]; linarith
  refine ⟨a * b * c / S, by positivity, by rw [div_lt_iff₀ S0]; exact h5, ?_, ?_, ?_, ?_⟩
  · rw [t1]; field_simp
  · rw [t2]; field_simp
  · rw [t3]; field_simp
  · rw [t1, t2, t3]; field_simp

lemma Flag.angle_ge (h : Flag X x y w) (sep : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → 4 ≤ nsq (x - y)) :
    π / 6 ≤ ang x y w := by
  obtain ⟨D, D0, D4, h1, _⟩ := h.sines
  have h2 := (h.sides_ge sep).1
  have h3 := ang_pos h.2.2.2.1
  by_contra hh
  push Not at hh
  have h4 : sin (ang x y w) < 1 / 2 := by
    rw [← sin_pi_div_six]
    exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pi_pos]) (by linarith [pi_pos]) hh
  rw [h1] at h2
  have h5 : 0 ≤ sin (ang x y w) := (sin_pos_of_pos_of_lt_pi h3.1 h3.2).le
  nlinarith

/-- The interior lemma for a good triangle. -/
theorem Flag.price (h : Flag X x y w) (sep : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → 4 ≤ nsq (x - y)) :
    corners (ang x y w) (ang y w x) (ang w x y) ‖w - y‖ ‖x - w‖ ‖y - x‖ ≤
      π * K * (crs (y - x) (w - x) / 2 - √3 + pass (ang x y w) ‖w - y‖ + pass (ang y w x) ‖x - w‖ +
        pass (ang w x y) ‖y - x‖) := by
  obtain ⟨D, D0, D4, h1, h2, h3, h4⟩ := h.sines
  obtain ⟨a2, b2, c2⟩ := h.sides_ge sep
  have T : Tr (ang x y w) (ang y w x) (ang w x y) ‖w - y‖ ‖x - w‖ ‖y - x‖ D := by
    refine ⟨triangle_sum h.2.2.2.1, h.angle_ge sep, h.rot.angle_ge sep, h.rot.rot.angle_ge sep, a2, b2, c2,
      h1, h2, h3, ?_, ?_, ?_⟩
    · have := norm_sub_le_norm_sub_add_norm_sub w x y
      rw [norm_sub_rev w x, norm_sub_rev x y] at this; linarith
    · have := norm_sub_le_norm_sub_add_norm_sub x y w
      rw [norm_sub_rev x y, norm_sub_rev y w] at this; linarith
    · have := norm_sub_le_norm_sub_add_norm_sub y w x
      rw [norm_sub_rev y w, norm_sub_rev w x] at this; linarith
  have := interior_sym T
  rwa [pays, h4] at this

/-- Everything passed across a long side is paid by the triangle or the leaf on the other side. -/
theorem transfer (G : Generic X) :
    ∑ f ∈ flags X, pass (ang f.2.2 f.1 f.2.1) ‖f.2.1 - f.1‖ ≤ ∑ e ∈ leaves X, t ‖e.2 - e.1‖ := by
  classical
  let g : ℂ → ℂ → ℝ := fun x y =>
    if ∃ w, Flag X x y w ∧ dt (w - x) (w - y) < 0 then t ‖y - x‖ else -t ‖y - x‖
  have h1 : ∀ f ∈ flags X, pass (ang f.2.2 f.1 f.2.1) ‖f.2.1 - f.1‖ = g f.1 f.2.1 := by
    rintro ⟨x, y, w⟩ hf
    have h := mem_flags.1 hf
    have e : dt (x - w) (y - w) = dt (w - x) (w - y) := by
      simp only [dt, Complex.sub_re, Complex.sub_im]; ring
    have h2 := ang_obtuse (p := w) (x := x) (y := y) (by rw [(crs_rot x y w).2]; exact h.2.2.2.1)
    rw [e] at h2
    simp only [pass, g]
    by_cases hd : dt (w - x) (w - y) < 0
    · rw [if_pos (h2.2 hd), if_pos ⟨w, h, hd⟩]
    · rw [if_neg (fun hh => hd (h2.1 hh)), if_neg]
      rintro ⟨w', h', hd'⟩
      rw [h.unique G h'] at hd; exact hd hd'
  rw [sum_congr rfl h1]
  refine chain_le G g (fun x y => t ‖y - x‖) ?_ ?_
  · rintro x y ⟨w, hw⟩ ⟨w', hw'⟩
    simp only [g]
    rw [norm_sub_rev x y]
    have h0 := t_nonneg ‖y - x‖
    split_ifs with a b b
    · exfalso
      obtain ⟨u, hu, hu'⟩ := a
      obtain ⟨v, hv, hv'⟩ := b
      have := hu.not_both_obtuse hv hu'
      have e : dt (v - x) (v - y) = dt (v - y) (v - x) := by simp only [dt]; ring
      linarith
    all_goals linarith
  · intro x y _
    simp only [g]
    split_ifs
    · exact le_rfl
    · linarith [t_nonneg ‖y - x‖]

/-- At most 12 good triangles meet at a point. -/
theorem degree_le (S : Star X) (sep : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → 4 ≤ nsq (x - y)) {v : ℂ} (hv : v ∈ X) :
    ∑ f ∈ flags X, (if f.1 = v then (1 : ℝ) else 0) ≤ 12 := by
  have h1 := angle_at_le S hv
  have h2 : ∑ f ∈ flags X, (if f.1 = v then (1 : ℝ) else 0) * (π / 6) ≤
      ∑ f ∈ flags X, (if f.1 = v then ang f.1 f.2.1 f.2.2 else 0) := by
    refine sum_le_sum ?_
    rintro ⟨x, y, w⟩ hf
    have h := (mem_flags.1 hf).angle_ge sep
    by_cases hx : x = v
    · simp only [hx, if_true, one_mul]; rw [← hx]; exact h
    · simp only [hx, if_false, zero_mul]; exact le_rfl
  rw [← sum_mul] at h2
  have hp := pi_pos
  by_contra hh
  push Not at hh
  have := mul_lt_mul_of_pos_right hh (show 0 < π / 6 by positivity)
  linarith

end

end CirclePacking.Turning
