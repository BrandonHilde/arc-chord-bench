import CirclePacking.TurningFlags
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan

/-!
# Angles seen from a point

`ang p x y` is the oriented angle at `p` from `x` to `y`, in `(-π, π]`. `around p x y w` adds it up along a
triangle. It is a full turn if `p` is inside, zero if `p` is outside, and the angle of the triangle if `p` is a corner.
-/

namespace CirclePacking.Turning

open Real ComplexConjugate

/-- Oriented angle at `p` from `x` to `y`. -/
noncomputable def ang (p x y : ℂ) : ℝ := Complex.arg ((y - p) * conj (x - p))

lemma mul_conj_im (a b : ℂ) : (b * conj a).im = crs a b := by simp [crs]; ring
lemma mul_conj_re (a b : ℂ) : (b * conj a).re = dt a b := by simp [dt]; ring

lemma ang_pos {p x y : ℂ} (h : 0 < crs (x - p) (y - p)) : 0 < ang p x y ∧ ang p x y < π := by
  rw [← mul_conj_im] at h
  refine ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.2 h.le) fun e => ?_, Complex.arg_lt_pi_iff.2 (Or.inr h.ne')⟩
  exact h.ne' (Complex.arg_eq_zero_iff.1 e.symm).2

lemma ang_neg {p x y : ℂ} (h : crs (x - p) (y - p) < 0) : ang p x y < 0 := by
  rw [← mul_conj_im] at h; exact Complex.arg_neg_iff.2 h

lemma ang_gt (p x y : ℂ) : -π < ang p x y := Complex.neg_pi_lt_arg _
lemma ang_le (p x y : ℂ) : ang p x y ≤ π := Complex.arg_le_pi _

lemma crs_neg_of_ang {p x y : ℂ} (h : ang p x y < 0) : crs (x - p) (y - p) < 0 := by
  rw [← mul_conj_im]; exact Complex.arg_neg_iff.1 h

lemma crs_pos_of_ang {p x y : ℂ} (h : 0 < ang p x y) (h' : ang p x y ≠ π) :
    0 < crs (x - p) (y - p) := by
  have h1 : ang p x y < π := lt_of_le_of_ne (ang_le _ _ _) h'
  rw [← mul_conj_im]
  have h2 := Complex.arg_nonneg_iff.1 h.le
  refine lt_of_le_of_ne h2 fun e => ?_
  rcases Complex.arg_lt_pi_iff.1 h1 with h3 | h3
  · exact h.ne' (Complex.arg_eq_zero_iff.2 ⟨h3, e.symm⟩)
  · exact h3 e.symm

lemma ang_ne_pi {p x y : ℂ} (h : crs (x - p) (y - p) ≠ 0 ∨ 0 ≤ dt (x - p) (y - p)) : ang p x y ≠ π := by
  intro e
  obtain ⟨h1, h2⟩ := Complex.arg_eq_pi_iff.1 e
  rw [mul_conj_re] at h1; rw [mul_conj_im] at h2
  rcases h with h | h
  · exact h h2
  · linarith

lemma ang_swap {p x y : ℂ} (h : ang p x y ≠ π) : ang p y x = -ang p x y := by
  have e : (x - p) * conj (y - p) = conj ((y - p) * conj (x - p)) := by simp [mul_comm]
  unfold ang at h ⊢
  rw [e, Complex.arg_conj, if_neg h]

@[simp] lemma ang_left (p y : ℂ) : ang p p y = 0 := by simp [ang]
@[simp] lemma ang_right (p x : ℂ) : ang p x p = 0 := by simp [ang]

/-- Angles along a triangle, seen from `p`. -/
noncomputable def around (p x y w : ℂ) : ℝ := ang p x y + ang p y w + ang p w x

lemma around_rot (p x y w : ℂ) : around p y w x = around p x y w := by unfold around; ring

lemma around_int {p x y w : ℂ} (hx : x ≠ p) (hy : y ≠ p) (hw : w ≠ p) :
    ∃ k : ℤ, around p x y w = 2 * π * k := by
  have hx' := sub_ne_zero.2 hx
  have hy' := sub_ne_zero.2 hy
  have hw' := sub_ne_zero.2 hw
  have cx := (map_ne_zero (starRingEnd ℂ)).2 hx'
  have cy := (map_ne_zero (starRingEnd ℂ)).2 hy'
  have cw := (map_ne_zero (starRingEnd ℂ)).2 hw'
  have h : ((around p x y w : ℝ) : Real.Angle) = (0 : ℝ) := by
    unfold around ang
    rw [Real.Angle.coe_add, Real.Angle.coe_add,
      ← Complex.arg_mul_coe_angle (mul_ne_zero hy' cx) (mul_ne_zero hw' cy),
      ← Complex.arg_mul_coe_angle (mul_ne_zero (mul_ne_zero hy' cx) (mul_ne_zero hw' cy))
        (mul_ne_zero hx' cw)]
    congr 1
    have e : (y - p) * conj (x - p) * ((w - p) * conj (y - p)) * ((x - p) * conj (w - p)) =
        ((Complex.normSq (x - p) * Complex.normSq (y - p) * Complex.normSq (w - p) : ℝ) : ℂ) := by
      push_cast; rw [← Complex.mul_conj, ← Complex.mul_conj, ← Complex.mul_conj]; ring
    rw [e, Complex.arg_ofReal_of_nonneg]
    have := Complex.normSq_nonneg (x - p)
    have := Complex.normSq_nonneg (y - p)
    have := Complex.normSq_nonneg (w - p)
    positivity
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h
  exact ⟨k, by linarith⟩

lemma around_inside {p x y w : ℂ} (h : Inside p x y w) : around p x y w = 2 * π := by
  obtain ⟨a, b, c⟩ := h
  have hx : x ≠ p := by rintro rfl; simp [crs] at a
  have hy : y ≠ p := by rintro rfl; simp [crs] at b
  have hw : w ≠ p := by rintro rfl; simp [crs] at c
  obtain ⟨k, hk⟩ := around_int hx hy hw
  have a' := ang_pos a
  have b' := ang_pos b
  have c' := ang_pos c
  have hp := pi_pos
  have h1 : (0 : ℝ) < k := by unfold around at hk; by_contra hh; push Not at hh; nlinarith
  have h2 : (k : ℝ) < 2 := by unfold around at hk; by_contra hh; push Not at hh; nlinarith
  have h3 : k = 1 := by
    have h1' : 0 < k := by exact_mod_cast h1
    have h2' : k < 2 := by exact_mod_cast h2
    omega
  rw [hk, h3]; norm_num

/-- From a point not on the sides of a counterclockwise triangle one sees nothing or a full turn. -/
lemma around_cases {p x y w : ℂ} (hx : x ≠ p) (hy : y ≠ p) (hw : w ≠ p)
    (h0 : 0 < crs (y - x) (w - x)) (h1 : ang p x y ≠ π) (h2 : ang p y w ≠ π) (h3 : ang p w x ≠ π) :
    around p x y w = 0 ∨ Inside p x y w := by
  obtain ⟨k, hk⟩ := around_int hx hy hw
  have hp := pi_pos
  have a1 := ang_gt p x y
  have a2 := ang_gt p y w
  have a3 := ang_gt p w x
  have b1 := lt_of_le_of_ne (ang_le p x y) h1
  have b2 := lt_of_le_of_ne (ang_le p y w) h2
  have b3 := lt_of_le_of_ne (ang_le p w x) h3
  have area : crs (x - p) (y - p) + crs (y - p) (w - p) + crs (w - p) (x - p) = crs (y - x) (w - x) := by
    simp only [crs, Complex.sub_re, Complex.sub_im]; ring
  have k1 : -1 < k := by
    by_contra hh; push Not at hh
    have : (k : ℝ) ≤ -1 := by exact_mod_cast hh
    unfold around at hk
    have s1 := crs_neg_of_ang (p := p) (x := x) (y := y) (by nlinarith)
    have s2 := crs_neg_of_ang (p := p) (x := y) (y := w) (by nlinarith)
    have s3 := crs_neg_of_ang (p := p) (x := w) (y := x) (by nlinarith)
    linarith
  rcases (show k = 0 ∨ 1 ≤ k by omega) with e | e
  · left; rw [hk, e]; simp
  · right
    have : (1 : ℝ) ≤ k := by exact_mod_cast e
    unfold around at hk
    exact ⟨crs_pos_of_ang (by nlinarith) h1, crs_pos_of_ang (by nlinarith) h2,
      crs_pos_of_ang (by nlinarith) h3⟩

/-- The angles of a triangle add up to a half turn. -/
lemma triangle_sum {x y w : ℂ} (h0 : 0 < crs (y - x) (w - x)) :
    ang x y w + ang y w x + ang w x y = π := by
  have hp := pi_pos
  have e1 : crs (w - y) (x - y) = crs (y - x) (w - x) := by
    simp only [crs, Complex.sub_re, Complex.sub_im]; ring
  have e2 : crs (x - w) (y - w) = crs (y - x) (w - x) := by
    simp only [crs, Complex.sub_re, Complex.sub_im]; ring
  have a1 := ang_pos (p := x) (x := y) (y := w) h0
  have a2 := ang_pos (p := y) (x := w) (y := x) (by rw [e1]; exact h0)
  have a3 := ang_pos (p := w) (x := x) (y := y) (by rw [e2]; exact h0)
  have hyx : y - x ≠ 0 := by intro e; rw [e] at h0; simp [crs] at h0
  have hwx : w - x ≠ 0 := by intro e; rw [e] at h0; simp [crs] at h0
  have hwy : w - y ≠ 0 := by intro e; rw [← e1, e] at h0; simp [crs] at h0
  have hxy : x - y ≠ 0 := by rw [← neg_sub]; exact neg_ne_zero.2 hyx
  have hxw : x - w ≠ 0 := by rw [← neg_sub]; exact neg_ne_zero.2 hwx
  have hyw : y - w ≠ 0 := by rw [← neg_sub]; exact neg_ne_zero.2 hwy
  have c1 := (map_ne_zero (starRingEnd ℂ)).2 hyx
  have c2 := (map_ne_zero (starRingEnd ℂ)).2 hwy
  have c3 := (map_ne_zero (starRingEnd ℂ)).2 hxw
  have h : ((ang x y w + ang y w x + ang w x y : ℝ) : Real.Angle) = (π : ℝ) := by
    unfold ang
    rw [Real.Angle.coe_add, Real.Angle.coe_add,
      ← Complex.arg_mul_coe_angle (mul_ne_zero hwx c1) (mul_ne_zero hxy c2),
      ← Complex.arg_mul_coe_angle (mul_ne_zero (mul_ne_zero hwx c1) (mul_ne_zero hxy c2))
        (mul_ne_zero hyw c3)]
    congr 1
    have e : (w - x) * conj (y - x) * ((x - y) * conj (w - y)) * ((y - w) * conj (x - w)) =
        ((-(Complex.normSq (w - x) * Complex.normSq (y - x) * Complex.normSq (w - y)) : ℝ) : ℂ) := by
      push_cast; rw [← Complex.mul_conj, ← Complex.mul_conj, ← Complex.mul_conj]
      simp only [map_sub]; ring
    rw [e, Complex.arg_ofReal_of_neg]
    have := Complex.normSq_pos.2 hwx
    have := Complex.normSq_pos.2 hyx
    have := Complex.normSq_pos.2 hwy
    have : 0 < Complex.normSq (w - x) * Complex.normSq (y - x) * Complex.normSq (w - y) := by positivity
    linarith
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h
  have h1 : (-1 : ℝ) < k := by by_contra hh; push Not at hh; nlinarith
  have h2 : (k : ℝ) < 1 := by by_contra hh; push Not at hh; nlinarith
  have h3 : k = 0 := by
    have h1' : -1 < k := by exact_mod_cast h1
    have h2' : k < 1 := by exact_mod_cast h2
    omega
  rw [h3] at hk; simp at hk; linarith

/-- If `p` is not strictly between the directions of `x` and `y`, the angle from `x` to `y` seen from the middle is a
difference of angles measured from the direction opposite to `p`. -/
lemma ang_split {p x y : ℂ} (h : 0 < crs x y) (hx : crs x p ≠ 0) (hy : crs p y ≠ 0)
    (hn : ¬ (0 < crs x p ∧ 0 < crs p y)) : ang 0 x y = ang 0 (-p) y - ang 0 (-p) x := by
  have hp := pi_pos
  have px : x ≠ 0 := by rintro rfl; simp [crs] at h
  have py : y ≠ 0 := by rintro rfl; simp [crs] at h
  have pp : -p ≠ 0 := by intro e; rw [neg_eq_zero] at e; rw [e] at hx; simp [crs] at hx
  have cs : ∀ a b : ℂ, crs (a - 0) (b - 0) = crs a b := by intro a b; simp
  have A := ang_pos (p := 0) (x := x) (y := y) (by rw [cs]; exact h)
  obtain ⟨k, hk⟩ := around_int (p := 0) pp px py
  have n1 : crs (-p) x = crs x p := by simp only [crs, Complex.neg_re, Complex.neg_im]; ring
  have n2 : crs (-p) y = -crs p y := by simp only [crs, Complex.neg_re, Complex.neg_im]; ring
  have s : ang 0 y (-p) = -ang 0 (-p) y :=
    ang_swap (ang_ne_pi (Or.inl (by rw [cs, n2]; exact neg_ne_zero.2 hy)))
  unfold around at hk
  rw [s] at hk
  have k0 : k = 0 := by
    have g1 := ang_gt 0 (-p) x
    have g2 := ang_gt 0 (-p) y
    have g3 := ang_le 0 (-p) x
    have g4 := ang_le 0 (-p) y
    have h1 : (-1 : ℝ) < k ∧ (k : ℝ) < 1 := by
      rcases lt_or_gt_of_ne hx with c1 | c1 <;> rcases lt_or_gt_of_ne hy with c2 | c2
      · have t1 := ang_neg (p := 0) (x := -p) (y := x) (by rw [cs, n1]; exact c1)
        have t2 := ang_pos (p := 0) (x := -p) (y := y) (by rw [cs, n2]; linarith)
        constructor <;> by_contra hh <;> push Not at hh <;> nlinarith
      · have t1 := ang_neg (p := 0) (x := -p) (y := x) (by rw [cs, n1]; exact c1)
        have t2 := ang_neg (p := 0) (x := -p) (y := y) (by rw [cs, n2]; linarith)
        constructor <;> by_contra hh <;> push Not at hh <;> nlinarith
      · have t1 := ang_pos (p := 0) (x := -p) (y := x) (by rw [cs, n1]; exact c1)
        have t2 := ang_pos (p := 0) (x := -p) (y := y) (by rw [cs, n2]; linarith)
        constructor <;> by_contra hh <;> push Not at hh <;> nlinarith
      · exact absurd ⟨c1, c2⟩ hn
    have h1' : -1 < k := by exact_mod_cast h1.1
    have h2' : k < 1 := by exact_mod_cast h1.2
    omega
  rw [k0] at hk; simp at hk; linarith

end CirclePacking.Turning
