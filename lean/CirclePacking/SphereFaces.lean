import CirclePacking.SphereMeasure

/-!
# The triangles of a set of points on a sphere

`Face X x y w`: the points `x, y, w` of `X` are in counterclockwise order, seen from outside, and all other points of `X`
are strictly below their plane. In general position these are the faces of the convex hull. No convex hull is used:

* `Face.third`, `Face.across`: each side of a face belongs to exactly one face on its other side;
* `Face.not_both`: the angles opposite to a common side are not both obtuse;
* `up_exists`, `up_unique`: for a direction `n`, a point `v` that is neither highest nor lowest has exactly one face
  `v, x, y` with `x` higher and `y` lower than `v`.
-/

namespace CirclePacking.Sphere

open Real

/-! ### Coordinates -/

def dot (x y : E) : ℝ := x 0 * y 0 + x 1 * y 1 + x 2 * y 2

def det (a b c : E) : ℝ :=
  a 0 * (b 1 * c 2 - b 2 * c 1) - a 1 * (b 0 * c 2 - b 2 * c 0) + a 2 * (b 0 * c 1 - b 1 * c 0)

/-- The cross product. -/
def cr (a b : E) : E := !₂[a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

lemma inner_eq (x y : E) : inner ℝ x y = dot x y := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [dot]; ring

lemma norm_sq (x : E) : ‖x‖ ^ 2 = dot x x := by rw [← real_inner_self_eq_norm_sq, inner_eq]

lemma dot_cr (a b c : E) : dot (cr a b) c = det a b c := by simp [dot, det, cr]; ring

lemma dot_comm (x y : E) : dot x y = dot y x := by unfold dot; ring

lemma dot_sub (n x v : E) : dot n (x - v) = dot n x - dot n v := by simp [dot]; ring

lemma sub_dot (x v n : E) : dot (x - v) n = dot x n - dot v n := by simp [dot]; ring

lemma dot_self_nonneg (x : E) : 0 ≤ dot x x := by rw [← norm_sq]; positivity

lemma dot_self_pos {x : E} (h : x ≠ 0) : 0 < dot x x := by
  rw [← norm_sq]; exact pow_pos (norm_pos_iff.2 h) 2

lemma dot_self_eq_zero {x : E} : dot x x = 0 ↔ x = 0 := by rw [← norm_sq]; simp

/-- Height of `z` above the plane through `x, y, w`, times a positive number if these are a face. -/
def above (x y w z : E) : ℝ := det (y - x) (w - x) (z - x)

lemma above_rot (x y w z : E) : above y w x z = above x y w z := by simp [above, det]; ring

lemma above_swap (x y w z : E) : above x y z w = -above x y w z := by simp [above, det]; ring

/-! ### Faces -/

/-- Points on a sphere in general position, with the middle of the sphere inside. -/
structure Conf (X : Finset E) (R : ℝ) : Prop where
  R0 : 0 < R
  round : ∀ x ∈ X, dot x x = R ^ 2
  gen : ∀ x ∈ X, ∀ y ∈ X, ∀ w ∈ X, ∀ z ∈ X, x ≠ y → x ≠ w → y ≠ w → z ≠ x → z ≠ y → z ≠ w → above x y w z ≠ 0
  inside : ∀ n : E, n ≠ 0 → ∃ x ∈ X, 0 < dot n x

structure Face (X : Finset E) (x y w : E) : Prop where
  hx : x ∈ X
  hy : y ∈ X
  hw : w ∈ X
  xy : x ≠ y
  xw : x ≠ w
  yw : y ≠ w
  below : ∀ z ∈ X, z ≠ x → z ≠ y → z ≠ w → above x y w z < 0

variable {X : Finset E} {R : ℝ} {x y w : E}

lemma Face.rot (h : Face X x y w) : Face X y w x :=
  ⟨h.hy, h.hw, h.hx, h.yw, h.xy.symm, h.xw.symm, fun z hz h1 h2 h3 => by
    rw [above_rot]; exact h.below z hz h3 h1 h2⟩

lemma above_self (x y w : E) : above x y w x = 0 ∧ above x y w y = 0 ∧ above x y w w = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [above, det] <;> ring

lemma Face.below' (h : Face X x y w) {z : E} (hz : z ∈ X) : above x y w z ≤ 0 := by
  obtain ⟨a, b, c⟩ := above_self x y w
  by_cases h1 : z = x
  · rw [h1, a]
  by_cases h2 : z = y
  · rw [h2, b]
  by_cases h3 : z = w
  · rw [h3, c]
  exact (h.below z hz h1 h2 h3).le

/-- A side in a given sense belongs to one face only. -/
lemma Face.third {w' : E} (h : Face X x y w) (h' : Face X x y w') : w' = w := by
  by_contra hne
  have h1 := h.below w' h'.hw h'.xw.symm h'.yw.symm hne
  have h2 := h'.below w h.hw h.xw.symm h.yw.symm (Ne.symm hne)
  rw [above_swap] at h2; linarith

lemma above_eq (x y w z : E) : above x y w z = dot (cr (y - x) (w - x)) z - dot (cr (y - x) (w - x)) x := by
  rw [above, ← dot_cr, dot_sub]

lemma cr_dot_first (x y w : E) : dot (cr (y - x) (w - x)) x = det x y w := by simp [dot, det, cr]; ring

lemma cr_ne (C : Conf X R) (h : Face X x y w) : cr (y - x) (w - x) ≠ 0 := by
  intro h0
  -- otherwise the three points are on a line
  have hx := C.round x h.hx
  have hy := C.round y h.hy
  have hw := C.round w h.hw
  obtain ⟨a, ha⟩ : ∃ a, a = y - x := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = w - x := ⟨_, rfl⟩
  have a0 : 0 < dot a a := dot_self_pos (by rw [ha]; exact sub_ne_zero.2 h.xy.symm)
  have b0 : 0 < dot b b := dot_self_pos (by rw [hb]; exact sub_ne_zero.2 h.xw.symm)
  have ab : 0 < dot (b - a) (b - a) := dot_self_pos (by
    rw [ha, hb, sub_sub_sub_cancel_right]; exact sub_ne_zero.2 h.yw.symm)
  have e1 : dot a a = -2 * dot x a := by
    have : dot y y = dot x x + 2 * dot x a + dot a a := by rw [ha]; simp [dot]; ring
    linarith
  have e2 : dot b b = -2 * dot x b := by
    have : dot w w = dot x x + 2 * dot x b + dot b b := by rw [hb]; simp [dot]; ring
    linarith
  rw [← ha, ← hb] at h0
  have c0 : cr a b 0 = 0 := by rw [h0]; rfl
  have c1 : cr a b 1 = 0 := by rw [h0]; rfl
  have c2 : cr a b 2 = 0 := by rw [h0]; rfl
  simp only [cr] at c0 c1 c2
  simp at c0 c1 c2
  -- `b (a·a) = a (a·b)`, so `x·b` and `b·b` can be compared
  have e3 : dot a a * dot x b = dot a b * dot x a := by
    simp only [dot]; linear_combination (a 1 * x 2 - a 2 * x 1) * c0 + (a 2 * x 0 - a 0 * x 2) * c1 +
      (a 0 * x 1 - a 1 * x 0) * c2
  have e4 : dot a a * dot b b = dot a b * dot a b := by
    simp only [dot]; linear_combination (a 1 * b 2 - a 2 * b 1) * c0 + (a 2 * b 0 - a 0 * b 2) * c1 +
      (a 0 * b 1 - a 1 * b 0) * c2
  have e5 : dot a a * dot b b = dot a b * dot a a := by rw [e2]; nth_rw 2 [e1]; linear_combination (-2) * e3
  have b1 : dot a b ≠ 0 := by
    intro h; rw [h, zero_mul] at e5; exact (mul_pos a0 b0).ne' e5
  have e6 : dot a b = dot a a := mul_left_cancel₀ b1 (by rw [← e4, e5])
  have e7 : dot b b = dot a a := mul_left_cancel₀ a0.ne' (by rw [e5, e6])
  have : dot (b - a) (b - a) = dot b b - 2 * dot a b + dot a a := by simp [dot]; ring
  rw [this, e6, e7] at ab; linarith

/-- The plane of a face does not go through the middle. -/
lemma Face.out (C : Conf X R) (h : Face X x y w) : 0 < det x y w := by
  obtain ⟨z, hz, h1⟩ := C.inside _ (cr_ne C h)
  have h2 := h.below' hz
  rw [above_eq, cr_dot_first] at h2
  linarith

lemma Face.other (C : Conf X R) (h : Face X x y w) : ∃ z ∈ X, z ≠ x ∧ z ≠ y ∧ z ≠ w := by
  obtain ⟨z, hz, h1⟩ := C.inside (-(cr (y - x) (w - x))) (neg_ne_zero.2 (cr_ne C h))
  have ho := h.out C
  have e : ∀ z, dot (-(cr (y - x) (w - x))) z = -(above x y w z + det x y w) := by
    intro z; rw [above_eq, cr_dot_first]; simp [dot]; ring
  rw [e] at h1
  obtain ⟨a, b, c⟩ := above_self x y w
  refine ⟨z, hz, ?_, ?_, ?_⟩ <;> rintro rfl
  · rw [a] at h1; linarith
  · rw [b] at h1; linarith
  · rw [c] at h1; linarith

/-- There is a face on the other side of each side. -/
lemma Face.across (C : Conf X R) (h : Face X x y w) : ∃ x', Face X w y x' := by
  classical
  have h' := h.rot   -- `y, w, x`
  obtain ⟨N, hN⟩ : ∃ N, N = cr (w - y) (x - y) := ⟨_, rfl⟩
  have N0 : 0 < dot N N := dot_self_pos (by rw [hN]; exact cr_ne C h')
  obtain ⟨M, hM⟩ : ∃ M, M = cr (w - y) N := ⟨_, rfl⟩
  have below : ∀ z ∈ X, z ≠ y → z ≠ w → z ≠ x → 0 < -dot N (z - y) := by
    intro z hz h1 h2 h3
    have := h'.below z hz h1 h2 h3
    rw [above, ← dot_cr, ← hN] at this; linarith
  obtain ⟨S, hS⟩ : ∃ S, S = X.filter fun z => z ≠ y ∧ z ≠ w ∧ z ≠ x := ⟨_, rfl⟩
  have ne : S.Nonempty := by
    obtain ⟨z, hz, h1, h2, h3⟩ := h.other C
    exact ⟨z, by rw [hS]; exact Finset.mem_filter.2 ⟨hz, h2, h3, h1⟩⟩
  obtain ⟨x', hx', best⟩ := Finset.exists_max_image S (fun z => dot M (z - y) / -dot N (z - y)) ne
  rw [hS] at hx' best
  obtain ⟨m1, m2, m3, m4⟩ := Finset.mem_filter.1 hx'
  have key : ∀ z, above w y x' z * dot N N = dot M (x' - y) * -dot N (z - y) * (-1) - -dot N (x' - y) * dot M (z - y) * (-1) := by
    intro z; rw [hM, hN]; simp [above, det, dot, cr]; ring
  refine ⟨x', h.hw, h.hy, m1, h.yw.symm, Ne.symm m3, Ne.symm m2, fun z hz h1 h2 h3 => ?_⟩
  have px := below x' m1 m2 m3 m4
  by_cases h4 : z = x
  · subst h4
    have e1 : dot N (z - y) = 0 := by rw [hN]; simp [dot, cr]; ring
    have e2 : dot M (z - y) = -dot N N := by rw [hM, hN]; simp [dot, cr]; ring
    have := key z
    rw [e1, e2] at this
    by_contra hh
    push Not at hh
    have := mul_nonneg hh N0.le
    nlinarith [mul_pos px N0]
  · have pz := below z hz h2 h1 h4
    have b := best z (Finset.mem_filter.2 ⟨hz, h2, h1, h4⟩)
    rw [div_le_div_iff₀ pz px] at b
    have le : above w y x' z ≤ 0 := by
      by_contra hh
      push Not at hh
      have := mul_pos hh N0
      rw [key] at this; linarith
    exact lt_of_le_of_ne le (C.gen w h.hw y h.hy x' m1 z hz h.yw.symm (Ne.symm m3) (Ne.symm m2) h1 h2 h3)

/-- The angles opposite to a common side are not both obtuse. -/
lemma Face.not_both (C : Conf X R) {x' : E} (h : Face X x y w) (h' : Face X w y x') (hne : x' ≠ x) :
    ¬ (dot (y - x) (w - x) < 0 ∧ dot (w - x') (y - x') < 0) := by
  rintro ⟨h1, h2⟩
  have hx := C.round x h.hx
  have hy := C.round y h.hy
  have hw := C.round w h.hw
  have hx' := C.round x' h'.hw
  have o1 := h.out C
  have o2 := h'.out C
  have b := h.below x' h'.hw hne h'.yw.symm h'.xw.symm
  obtain ⟨m, hm⟩ : ∃ m, m = y + w := ⟨_, rfl⟩
  have e1 : 2 * dot m x - dot m m = -2 * dot (y - x) (w - x) := by
    have : dot (y - x) (w - x) = dot x x - dot m x + dot y w := by rw [hm]; simp [dot]; ring
    have : dot m m = dot y y + dot w w + 2 * dot y w := by rw [hm]; simp [dot]; ring
    linarith
  have e2 : 2 * dot m x' - dot m m = -2 * dot (w - x') (y - x') := by
    have : dot (w - x') (y - x') = dot x' x' - dot m x' + dot y w := by rw [hm]; simp [dot]; ring
    have : dot m m = dot y y + dot w w + 2 * dot y w := by rw [hm]; simp [dot]; ring
    linarith
  have e3 : dot m m * above x y w x' = det w y x' * (2 * dot m x - dot m m) + det x y w * (2 * dot m x' - dot m m) := by
    have hyw : dot y y - dot w w = 0 := by linarith
    have : dot m m * above x y w x' - (det w y x' * (2 * dot m x - dot m m) + det x y w * (2 * dot m x' - dot m m)) =
        (dot y y - dot w w) * (-det x x' (y + w)) := by
      rw [hm]; simp [dot, above, det]; ring
    rw [hyw, zero_mul] at this; linarith
  rw [e1, e2] at e3
  have := mul_nonneg (dot_self_nonneg m) (neg_nonneg.2 b.le)
  nlinarith [mul_pos o1 (neg_pos.2 h2), mul_pos o2 (neg_pos.2 h1)]

/-! ### A direction -/

/-- The face `v, x, y` goes up to `x` and down to `y`, for the direction `n`. -/
def Up (n v x y : E) : Prop := 0 < dot n (x - v) ∧ dot n (y - v) < 0

lemma up_unique {n v x y x' y' : E} (h : Face X v x y) (h' : Face X v x' y') (u : Up n v x y) (u' : Up n v x' y') :
    x' = x ∧ y' = y := by
  by_contra hne
  have xy' : x' ≠ y := by rintro rfl; exact absurd u'.1 (not_lt.2 u.2.le)
  have yx' : y' ≠ x := by rintro rfl; exact absurd u.1 (not_lt.2 u'.2.le)
  have e : dot n (x' - v) * above v x y y' - dot n (y' - v) * above v x y x' +
      (dot n (x - v) * above v x' y' y - dot n (y - v) * above v x' y' x) = 0 := by
    simp [above, det, dot]; ring
  obtain ⟨a1, a2⟩ := u
  obtain ⟨b1, b2⟩ := u'
  have c1 := h.below' h'.hy
  have c2 := h.below' h'.hw
  have c3 := h'.below' h.hy
  have c4 := h'.below' h.hw
  have d1 := mul_nonneg b1.le (neg_nonneg.2 c2)
  have d2 := mul_nonneg (neg_nonneg.2 b2.le) (neg_nonneg.2 c1)
  have d3 := mul_nonneg a1.le (neg_nonneg.2 c4)
  have d4 := mul_nonneg (neg_nonneg.2 a2.le) (neg_nonneg.2 c3)
  by_cases hx : x' = x
  · have hy : y' ≠ y := fun hy => hne ⟨hx, hy⟩
    have := h.below y' h'.hw h'.xw.symm yx' hy
    have := mul_pos b1 (neg_pos.2 this)
    linarith
  · have := h.below x' h'.hy h'.xy.symm hx xy'
    have := mul_pos (neg_pos.2 b2) (neg_pos.2 this)
    linarith

lemma lower (C : Conf X R) {v x : E} (hv : v ∈ X) (hx : x ∈ X) (h : x ≠ v) : dot v (x - v) < 0 := by
  have h1 := C.round v hv
  have h2 := C.round x hx
  have h3 : 0 < dot (x - v) (x - v) := dot_self_pos (sub_ne_zero.2 h)
  have : dot x x = dot v v + 2 * dot v (x - v) + dot (x - v) (x - v) := by simp [dot]; ring
  linarith

lemma up_exists (C : Conf X R) {n v : E} (hn : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → dot n x ≠ dot n y) (hv : v ∈ X)
    (hi : ∃ x ∈ X, dot n v < dot n x) (lo : ∃ y ∈ X, dot n y < dot n v) : ∃ x y, Face X v x y ∧ Up n v x y := by
  classical
  obtain ⟨a, ha⟩ : ∃ a : E → ℝ, a = fun z => dot n (z - v) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : E → ℝ, g = fun z => dot v (z - v) := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : E → ℝ, τ = fun z => dot (cr n v) (z - v) := ⟨_, rfl⟩
  -- the crossing point of the segment `x y` with the plane, in two coordinates
  obtain ⟨G, hG⟩ : ∃ G : E × E → ℝ, G = fun q => a q.1 * g q.2 - a q.2 * g q.1 := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : E × E → ℝ, T = fun q => a q.1 * τ q.2 - a q.2 * τ q.1 := ⟨_, rfl⟩
  have aval : ∀ z, a z = dot n z - dot n v := by intro z; rw [ha]; exact dot_sub n z v
  have gneg : ∀ z ∈ X, z ≠ v → g z < 0 := by intro z hz h; rw [hg]; exact lower C hv hz h
  obtain ⟨U, hU⟩ : ∃ U, U = X.filter fun z => 0 < a z := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = X.filter fun z => a z < 0 := ⟨_, rfl⟩
  have memU : ∀ z, z ∈ U ↔ z ∈ X ∧ 0 < a z := by intro z; rw [hU]; exact Finset.mem_filter
  have memL : ∀ z, z ∈ L ↔ z ∈ X ∧ a z < 0 := by intro z; rw [hL]; exact Finset.mem_filter
  have av : a v = 0 := by rw [aval]; ring
  have neU : ∀ z ∈ X, a z ≠ 0 → z ≠ v := by rintro z _ h rfl; exact h av
  have ne : (U ×ˢ L).Nonempty := by
    obtain ⟨x, hx, h1⟩ := hi
    obtain ⟨y, hy, h2⟩ := lo
    exact ⟨(x, y), Finset.mem_product.2 ⟨(memU x).2 ⟨hx, by rw [aval]; linarith⟩, (memL y).2 ⟨hy, by rw [aval]; linarith⟩⟩⟩
  obtain ⟨⟨x, y⟩, hxy, best⟩ := Finset.exists_max_image (U ×ˢ L) (fun q => T q / G q) ne
  obtain ⟨mx, my⟩ := Finset.mem_product.1 hxy
  obtain ⟨hx, ax⟩ := (memU x).1 mx
  obtain ⟨hy, ay⟩ := (memL y).1 my
  have xv := neU x hx ax.ne'
  have yv := neU y hy ay.ne
  have Gneg : ∀ q ∈ U ×ˢ L, G q < 0 := by
    rintro ⟨p, q⟩ h
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 h
    obtain ⟨hp, ap⟩ := (memU p).1 h1
    obtain ⟨hq, aq⟩ := (memL q).1 h2
    have g1 := mul_pos ap (neg_pos.2 (gneg q hq (neU q hq aq.ne)))
    have g2 := mul_pos (neg_pos.2 aq) (neg_pos.2 (gneg p hp (neU p hp ap.ne')))
    rw [hG]; simp only; linarith
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = dot (cr n v) (cr n v) := ⟨_, rfl⟩
  have Q0 : 0 < Q := by
    rw [hQ]
    refine dot_self_pos fun h => ?_
    have h1 : dot v v * a x = dot n v * g x := by
      have : dot v v * a x - dot n v * g x = dot (cr n v) (cr (x - v) v) := by
        rw [ha, hg]; simp [dot, cr]; ring
      rw [h] at this
      have z : dot 0 (cr (x - v) v) = 0 := by simp [dot]
      rw [z] at this; linarith
    have h2 : dot v v * a y = dot n v * g y := by
      have : dot v v * a y - dot n v * g y = dot (cr n v) (cr (y - v) v) := by
        rw [ha, hg]; simp [dot, cr]; ring
      rw [h] at this
      have z : dot 0 (cr (y - v) v) = 0 := by simp [dot]
      rw [z] at this; linarith
    have v0 : 0 < dot v v := by rw [C.round v hv]; exact pow_pos C.R0 2
    have h3 := mul_pos v0 ax
    have h4 := mul_neg_of_pos_of_neg v0 ay
    rw [h1] at h3
    rw [h2] at h4
    have g1 := gneg x hx xv
    have g2 := gneg y hy yv
    have h5 : dot n v < 0 := by by_contra hh; push Not at hh; nlinarith
    nlinarith
  have xy : x ≠ y := by rintro rfl; linarith
  refine ⟨x, y, ⟨hv, hx, hy, xv.symm, yv.symm, xy, fun z hz h1 h2 h3 => ?_⟩, by rw [ha] at ax ay; exact ⟨ax, ay⟩⟩
  have az : a z ≠ 0 := by rw [aval, sub_ne_zero]; exact hn z hz v hv h1
  have cmp : ∀ q ∈ U ×ˢ L, 0 ≤ T (x, y) * G q - T q * G (x, y) := by
    intro q hq
    have b := best q hq
    have b' := mul_le_mul_of_nonneg_right b (mul_pos_of_neg_of_neg (Gneg q hq) (Gneg _ hxy)).le
    have e1 : T q / G q * (G q * G (x, y)) = T q * G (x, y) := by have := (Gneg q hq).ne; field_simp
    have e2 : T (x, y) / G (x, y) * (G q * G (x, y)) = T (x, y) * G q := by have := (Gneg _ hxy).ne; field_simp
    rw [e1, e2] at b'; linarith
  have le : above v x y z ≤ 0 := by
    rcases lt_or_gt_of_ne az with h | h
    · have c := cmp (x, z) (Finset.mem_product.2 ⟨mx, (memL z).2 ⟨hz, h⟩⟩)
      have e : T (x, y) * G (x, z) - T (x, z) * G (x, y) = -(a x * above v x y z * Q) := by
        rw [hT, hG, hQ, ha, hg, hτ]; simp only [above, det, dot, cr, PiLp.sub_apply]; simp; ring
      rw [e] at c
      by_contra hh
      push Not at hh
      have := mul_pos (mul_pos ax hh) Q0
      linarith
    · have c := cmp (z, y) (Finset.mem_product.2 ⟨(memU z).2 ⟨hz, h⟩, my⟩)
      have e : T (x, y) * G (z, y) - T (z, y) * G (x, y) = a y * above v x y z * Q := by
        rw [hT, hG, hQ, ha, hg, hτ]; simp only [above, det, dot, cr, PiLp.sub_apply]; simp; ring
      rw [e] at c
      by_contra hh
      push Not at hh
      have := mul_pos (mul_pos (neg_pos.2 ay) hh) Q0
      linarith
  exact lt_of_le_of_ne le (C.gen v hv x hx y hy z hz xv.symm yv.symm xy h1 h2 h3)

end CirclePacking.Sphere
