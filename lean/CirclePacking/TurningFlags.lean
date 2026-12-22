import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
# Good triangles of a finite set of points

`X` is a finite set of points of the plane (complex numbers). A *flag* `(x, y, w)` is a triangle with
corners in `X`, in counterclockwise order, whose circle has radius less than 2 and no point of `X` inside.
Every such triangle gives three flags, one for each side `x → y`.

* `roll`: roll a circle through two points `x, y` of `X` over to the right of `x → y`. Either it meets a third
  point while its radius is less than 2, which gives a flag on that side, or the disk of radius 2 is empty.
* `Flag.unique`: a directed side belongs to at most one flag, if no four points of `X` lie on a circle.
* `Flag.not_both_obtuse`: the two angles facing a side are not both obtuse.
* `Flag.same_circle`: two good triangles with a common inner point have the same circle.
-/

namespace CirclePacking.Turning

/-- Cross product. -/
def crs (a b : ℂ) : ℝ := a.re * b.im - a.im * b.re
/-- Dot product. -/
def dt (a b : ℂ) : ℝ := a.re * b.re + a.im * b.im
/-- Squared length. -/
def nsq (a : ℂ) : ℝ := a.re ^ 2 + a.im ^ 2

lemma nsq_eq (a : ℂ) : nsq a = ‖a‖ ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply, nsq]; ring
lemma nsq_nonneg (a : ℂ) : 0 ≤ nsq a := by unfold nsq; positivity
lemma nsq_pos {a : ℂ} (h : a ≠ 0) : 0 < nsq a := by rw [nsq_eq]; positivity
lemma norm_le_iff {a b : ℂ} : ‖a‖ ≤ ‖b‖ ↔ nsq a ≤ nsq b := by
  rw [nsq_eq, nsq_eq]; exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).symm
lemma norm_eq_iff {a b : ℂ} : ‖a‖ = ‖b‖ ↔ nsq a = nsq b := by
  rw [nsq_eq, nsq_eq]; exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).symm
lemma norm_lt_two {a : ℂ} : ‖a‖ < 2 ↔ nsq a < 4 := by
  rw [nsq_eq]; constructor
  · intro h; nlinarith [norm_nonneg a]
  · intro h; nlinarith [norm_nonneg a]
lemma two_le_norm {a : ℂ} : 2 ≤ ‖a‖ ↔ 4 ≤ nsq a := by
  rw [← not_lt, norm_lt_two, not_lt]

/-- A counterclockwise triangle of `X` with an empty circle of radius less than 2. -/
def Flag (X : Finset ℂ) (x y w : ℂ) : Prop :=
  x ∈ X ∧ y ∈ X ∧ w ∈ X ∧ 0 < crs (y - x) (w - x) ∧
    ∃ c : ℂ, nsq (y - c) = nsq (x - c) ∧ nsq (w - c) = nsq (x - c) ∧ nsq (x - c) < 4 ∧
      ∀ z ∈ X, nsq (x - c) ≤ nsq (z - c)

lemma Flag.rot {X : Finset ℂ} {x y w : ℂ} (h : Flag X x y w) : Flag X y w x := by
  obtain ⟨hx, hy, hw, h0, c, h1, h2, h3, h4⟩ := h
  refine ⟨hy, hw, hx, ?_, c, by rw [h1, h2], h1.symm, by rw [h1]; exact h3, by rw [h1]; exact h4⟩
  simp only [crs, Complex.sub_re, Complex.sub_im] at h0 ⊢; linarith

/-- The centres of the circles through `x` and `y`. -/
noncomputable def ctr (x y : ℂ) (s : ℝ) : ℂ :=
  ⟨(x.re + y.re) / 2 + s * (y.im - x.im), (x.im + y.im) / 2 - s * (y.re - x.re)⟩

lemma ctr_x (x y : ℂ) (s : ℝ) : nsq (x - ctr x y s) = nsq (y - x) * (1 / 4 + s ^ 2) := by
  simp only [nsq, ctr, Complex.sub_re, Complex.sub_im]; ring

lemma ctr_y (x y : ℂ) (s : ℝ) : nsq (y - ctr x y s) = nsq (x - ctr x y s) := by
  simp only [nsq, ctr, Complex.sub_re, Complex.sub_im]; ring

lemma ctr_pow (x y z : ℂ) (s : ℝ) : nsq (z - ctr x y s) =
    nsq (x - ctr x y s) + (dt (z - x) (z - y) + 2 * s * crs (y - x) (z - x)) := by
  simp only [nsq, ctr, dt, crs, Complex.sub_re, Complex.sub_im]; ring

lemma ctr_swap (x y : ℂ) (s : ℝ) : ctr y x (-s) = ctr x y s := by
  apply Complex.ext <;> simp only [ctr] <;> ring

lemma ctr_side (x y : ℂ) (s : ℝ) : crs (y - x) (ctr x y s - x) = -s * nsq (y - x) := by
  simp only [nsq, ctr, crs, Complex.sub_re, Complex.sub_im]; ring

lemma exists_ctr {x y c : ℂ} (hxy : y ≠ x) (h : nsq (y - c) = nsq (x - c)) : ∃ s, c = ctr x y s := by
  have h0 := nsq_pos (sub_ne_zero.2 hxy)
  refine ⟨-crs (y - x) (c - x) / nsq (y - x), ?_⟩
  simp only [nsq, Complex.sub_re, Complex.sub_im] at h h0
  apply Complex.ext <;> simp only [ctr, crs, nsq, Complex.sub_re, Complex.sub_im] <;>
    rw [← sub_eq_zero] <;> field_simp
  · linear_combination (x.re - y.re) * h
  · linear_combination (x.im - y.im) * h

lemma Flag.ne {X : Finset ℂ} {x y w : ℂ} (h : Flag X x y w) : y ≠ x := by
  rintro rfl
  have := h.2.2.2.1
  simp [crs] at this

/-- The circle of a flag as a member of the pencil through `x, y`. -/
lemma Flag.param {X : Finset ℂ} {x y w : ℂ} (h : Flag X x y w) :
    ∃ s : ℝ, dt (w - x) (w - y) + 2 * s * crs (y - x) (w - x) = 0 ∧
      nsq (y - x) * (1 / 4 + s ^ 2) < 4 ∧
      ∀ z ∈ X, 0 ≤ dt (z - x) (z - y) + 2 * s * crs (y - x) (z - x) := by
  obtain ⟨hx, hy, hw, h0, c, h1, h2, h3, h4⟩ := id h
  obtain ⟨s, rfl⟩ := exists_ctr h.ne h1
  refine ⟨s, ?_, by rw [← ctr_x]; exact h3, fun z hz => ?_⟩
  · have := ctr_pow x y w s; linarith
  · have := ctr_pow x y z s; linarith [h4 z hz]

/-- Rolling a circle over the side `x → y` to its right. -/
theorem roll {X : Finset ℂ} {x y : ℂ} (hx : x ∈ X) (hy : y ∈ X) (hxy : y ≠ x) {s₀ : ℝ}
    (hs : nsq (y - x) * (1 / 4 + s₀ ^ 2) < 4)
    (he : ∀ z ∈ X, 0 ≤ dt (z - x) (z - y) + 2 * s₀ * crs (y - x) (z - x)) :
    (∃ w, Flag X y x w) ∨ ∃ c : ℂ, nsq (x - c) = 4 ∧ nsq (y - c) = 4 ∧ crs (y - x) (c - x) < 0 ∧
      ∀ z ∈ X, 4 ≤ nsq (z - c) := by
  classical
  have h0 := nsq_pos (sub_ne_zero.2 hxy)
  have h1 : 0 < 4 / nsq (y - x) - 1 / 4 := by
    have h2 : nsq (y - x) * (1 / 4) < 4 := by nlinarith [sq_nonneg s₀]
    have : 1 / 4 < 4 / nsq (y - x) := by rw [lt_div_iff₀ h0]; linarith
    linarith
  obtain ⟨s₂, hs₂, hs₂'⟩ : ∃ s₂ : ℝ, 0 < s₂ ∧ s₂ ^ 2 = 4 / nsq (y - x) - 1 / 4 :=
    ⟨_, Real.sqrt_pos.2 h1, Real.sq_sqrt h1.le⟩
  have h2 : nsq (y - x) * (1 / 4 + s₂ ^ 2) = 4 := by rw [hs₂']; field_simp; ring
  have h3 : s₀ ^ 2 < s₂ ^ 2 := by nlinarith
  have h4 := abs_lt_of_sq_lt_sq' h3 hs₂.le
  set Y := X.filter fun z => crs (y - x) (z - x) < 0 with hY
  set f : ℂ → ℝ := fun z => dt (z - x) (z - y) / (-2 * crs (y - x) (z - x)) with hf
  have key : ∀ z s, crs (y - x) (z - x) < 0 →
      (0 ≤ dt (z - x) (z - y) + 2 * s * crs (y - x) (z - x) ↔ s ≤ f z) := by
    intro z s hz
    rw [hf]; simp only
    rw [le_div_iff₀ (by linarith)]
    constructor <;> intro h <;> linarith
  by_cases hall : ∀ z ∈ Y, s₂ ≤ f z
  · right
    refine ⟨ctr x y s₂, by rw [ctr_x, h2], by rw [ctr_y, ctr_x, h2], ?_, fun z hz => ?_⟩
    · rw [ctr_side]; nlinarith
    · rw [ctr_pow, ctr_x, h2]
      rcases lt_or_ge (crs (y - x) (z - x)) 0 with h | h
      · have := (key z s₂ h).2 (hall z (Finset.mem_filter.2 ⟨hz, h⟩)); linarith
      · have := he z hz
        nlinarith
  · left
    push Not at hall
    obtain ⟨z₀, hz₀, hz₀'⟩ := hall
    obtain ⟨w, hw, hmin⟩ := Finset.exists_min_image Y f ⟨z₀, hz₀⟩
    obtain ⟨hwX, hw0⟩ := Finset.mem_filter.1 hw
    have a1 : f w < s₂ := (hmin z₀ hz₀).trans_lt hz₀'
    have a2 : s₀ ≤ f w := (key w s₀ hw0).1 (he w hwX)
    have a3 : (f w) ^ 2 < s₂ ^ 2 := by nlinarith
    have a4 : dt (w - x) (w - y) + 2 * f w * crs (y - x) (w - x) = 0 := by
      have : f w * (-2 * crs (y - x) (w - x)) = dt (w - x) (w - y) :=
        div_mul_cancel₀ _ (by linarith)
      linarith
    refine ⟨w, hy, hx, hwX, ?_, ctr x y (f w), (ctr_y x y _).symm, ?_, ?_, fun z hz => ?_⟩
    · simp only [crs, Complex.sub_re, Complex.sub_im] at hw0 ⊢; linarith
    · rw [ctr_pow, a4, ctr_y]; ring
    · rw [ctr_y, ctr_x]; nlinarith
    · rw [ctr_y, ctr_pow x y z]
      rcases lt_or_ge (crs (y - x) (z - x)) 0 with h | h
      · have := (key z (f w) h).2 (hmin z (Finset.mem_filter.2 ⟨hz, h⟩)); linarith
      · have := he z hz
        nlinarith

/-- No four points on a circle, and the middle is not in line with two of the points. -/
structure Generic (X : Finset ℂ) : Prop where
  circ : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, ∀ w ∈ X, x ≠ y → x ≠ z → y ≠ z → w ≠ x → w ≠ y → w ≠ z →
    ∀ c : ℂ, nsq (y - c) = nsq (x - c) → nsq (z - c) = nsq (x - c) → nsq (w - c) ≠ nsq (x - c)
  line : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → crs x y ≠ 0

lemma Flag.ne' {X : Finset ℂ} {x y w : ℂ} (h : Flag X x y w) : w ≠ y ∧ x ≠ w :=
  ⟨h.rot.ne, h.rot.rot.ne⟩

/-- A point of `X` on the circle of a flag is one of its corners. -/
lemma Flag.on_circle {X : Finset ℂ} (G : Generic X) {x y w c z : ℂ} (h : Flag X x y w)
    (h1 : nsq (y - c) = nsq (x - c)) (h2 : nsq (w - c) = nsq (x - c)) (hz : z ∈ X)
    (h3 : nsq (z - c) = nsq (x - c)) : z = x ∨ z = y ∨ z = w := by
  by_contra hn
  push Not at hn
  exact G.circ x h.1 y h.2.1 w h.2.2.1 z hz h.ne.symm h.ne'.2 h.ne'.1.symm hn.1 hn.2.1 hn.2.2 c h1 h2 h3

theorem Flag.unique {X : Finset ℂ} (G : Generic X) {x y w w' : ℂ} (h : Flag X x y w)
    (h' : Flag X x y w') : w = w' := by
  obtain ⟨s, a1, a2, a3⟩ := h.param
  obtain ⟨s', b1, b2, b3⟩ := h'.param
  have c1 := h.2.2.2.1
  have c2 := h'.2.2.2.1
  have d1 := b3 w h.2.2.1
  have d2 := a3 w' h'.2.2.1
  have e : s = s' := by
    apply le_antisymm <;> by_contra hh <;> push Not at hh <;> nlinarith
  subst e
  have k := ctr_pow x y w s
  have k' := ctr_pow x y w' s
  rcases h.on_circle G (c := ctr x y s) (ctr_y x y s) (by rw [k, a1, add_zero]) h'.2.2.1
    (by rw [k', b1, add_zero]) with r | r | r
  · exact absurd r.symm h'.ne'.2
  · exact absurd r h'.ne'.1
  · exact r.symm

theorem Flag.not_both_obtuse {X : Finset ℂ} {x y w w' : ℂ} (h : Flag X x y w) (h' : Flag X y x w')
    (h0 : dt (w - x) (w - y) < 0) : 0 < dt (w' - x) (w' - y) := by
  obtain ⟨s, a1, a2, a3⟩ := h.param
  have c1 := h.2.2.2.1
  have c2 : crs (y - x) (w' - x) < 0 := by
    have := h'.2.2.2.1
    simp only [crs, Complex.sub_re, Complex.sub_im] at this ⊢; linarith
  have hs : 0 < s := by by_contra hh; push Not at hh; nlinarith
  have := a3 w' h'.2.2.1
  nlinarith

/-- `p` is strictly inside the counterclockwise triangle `x y w`. -/
def Inside (p x y w : ℂ) : Prop :=
  0 < crs (x - p) (y - p) ∧ 0 < crs (y - p) (w - p) ∧ 0 < crs (w - p) (x - p)

lemma Inside.rot {p x y w : ℂ} (h : Inside p x y w) : Inside p y w x := ⟨h.2.1, h.2.2, h.1⟩

/-- A point strictly inside a triangle is strictly inside its circle. -/
lemma Inside.in_circle {p x y w c : ℂ} (h : Inside p x y w) (h1 : nsq (y - c) = nsq (x - c))
    (h2 : nsq (w - c) = nsq (x - c)) : nsq (p - c) < nsq (x - c) := by
  obtain ⟨a, b, d⟩ := h
  have hpx : x - p ≠ 0 := by rintro e; rw [e] at a; simp [crs] at a
  have hpy : y - p ≠ 0 := by rintro e; rw [e] at b; simp [crs] at b
  have hpw : w - p ≠ 0 := by rintro e; rw [e] at d; simp [crs] at d
  have n1 := nsq_pos hpx
  have n2 := nsq_pos hpy
  have n3 := nsq_pos hpw
  have id1 : crs (y - p) (w - p) * nsq (x - p) + crs (w - p) (x - p) * nsq (y - p) +
      crs (x - p) (y - p) * nsq (w - p) = (crs (y - p) (w - p) + crs (w - p) (x - p) +
        crs (x - p) (y - p)) * (nsq (x - c) - nsq (p - c)) +
        crs (w - p) (x - p) * (nsq (y - c) - nsq (x - c)) +
        crs (x - p) (y - p) * (nsq (w - c) - nsq (x - c)) := by
    simp only [crs, nsq, Complex.sub_re, Complex.sub_im]; ring
  rw [h1, h2, sub_self, mul_zero, mul_zero, add_zero, add_zero] at id1
  by_contra hh
  push Not at hh
  have m1 := mul_pos b n1
  have m2 := mul_pos d n2
  have m3 := mul_pos a n3
  nlinarith

/-- Two flags whose triangles have a common inner point have the same corners. -/
theorem Flag.same {X : Finset ℂ} (G : Generic X) {p x y w x' y' w' : ℂ} (h : Flag X x y w)
    (h' : Flag X x' y' w') (hp : Inside p x y w) (hp' : Inside p x' y' w') :
    x' = x ∨ x' = y ∨ x' = w := by
  obtain ⟨hx, hy, hw, h0, c, h1, h2, h3, h4⟩ := id h
  obtain ⟨hx', hy', hw', h0', c', h1', h2', h3', h4'⟩ := id h'
  -- `u` is the difference of the powers with respect to the two circles, an affine function
  obtain ⟨u, hu⟩ : ∃ u : ℂ → ℝ, u = fun z => (nsq (z - c) - nsq (x - c)) - (nsq (z - c') - nsq (x' - c')) :=
    ⟨_, rfl⟩
  have aff : ∀ a b d : ℂ, crs (b - p) (d - p) * u a + crs (d - p) (a - p) * u b +
      crs (a - p) (b - p) * u d = (crs (b - p) (d - p) + crs (d - p) (a - p) + crs (a - p) (b - p)) * u p := by
    intro a b d; rw [hu]
    simp only [crs, nsq, Complex.sub_re, Complex.sub_im]; ring
  have e1 := aff x y w
  have e2 := aff x' y' w'
  obtain ⟨i1, i2, i3⟩ := hp
  obtain ⟨j1, j2, j3⟩ := hp'
  have u1 : u x ≤ 0 := by rw [hu]; simp only; linarith [h4' x hx]
  have u2 : u y ≤ 0 := by rw [hu]; simp only; linarith [h4' y hy]
  have u3 : u w ≤ 0 := by rw [hu]; simp only; linarith [h4' w hw]
  have v1 : 0 ≤ u x' := by rw [hu]; simp only; linarith [h4 x' hx']
  have v2 : 0 ≤ u y' := by rw [hu]; simp only; linarith [h4 y' hy']
  have v3 : 0 ≤ u w' := by rw [hu]; simp only; linarith [h4 w' hw']
  have p1 : u p ≤ 0 := by
    by_contra hh; push Not at hh
    nlinarith [mul_nonneg i2.le (neg_nonneg.2 u1), mul_nonneg i3.le (neg_nonneg.2 u2),
      mul_nonneg i1.le (neg_nonneg.2 u3)]
  have p2 : u x' = 0 := by
    by_contra hh
    have : 0 < u x' := lt_of_le_of_ne v1 (Ne.symm hh)
    nlinarith [mul_pos j2 this, mul_nonneg j3.le v2, mul_nonneg j1.le v3]
  refine h.on_circle G h1 h2 hx' ?_
  rw [hu] at p2; simp only at p2; linarith

end CirclePacking.Turning
