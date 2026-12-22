import CirclePacking.TurningAngles

/-!
# Counting with angles

`flags X` are the good triangles of `X`, each listed once for every side, and `leaves X` the directed sides
with a good triangle on the left and none on the right.

* `chain`: sums over sides that cancel in opposite directions reduce to the leaves;
* `turn`: the leaves go round the middle exactly once;
* `count`: `#flags / 3 = 2 #X - #leaves - 2`, the triangle count, without any planar topology.

About the leaves only two facts are used (`Star`): the middle is on their left, and no point of `X` lies
behind them.
-/

namespace CirclePacking.Turning

open Real Finset

open Classical in
/-- Good triangles with a marked first side. -/
noncomputable def flags (X : Finset ℂ) : Finset (ℂ × ℂ × ℂ) :=
  (X ×ˢ X ×ˢ X).filter fun f => Flag X f.1 f.2.1 f.2.2

open Classical in
/-- Directed sides of good triangles. -/
noncomputable def sides (X : Finset ℂ) : Finset (ℂ × ℂ) :=
  (X ×ˢ X).filter fun e => ∃ w, Flag X e.1 e.2 w

open Classical in
/-- Sides with a good triangle on the left only. -/
noncomputable def leaves (X : Finset ℂ) : Finset (ℂ × ℂ) :=
  (sides X).filter fun e => ¬ ∃ w, Flag X e.2 e.1 w

variable {X : Finset ℂ}

lemma mem_flags {x y w : ℂ} : (x, y, w) ∈ flags X ↔ Flag X x y w := by
  simp only [flags, mem_filter, mem_product, and_iff_right_iff_imp]
  exact fun h => ⟨h.1, h.2.1, h.2.2.1⟩

lemma mem_sides {x y : ℂ} : (x, y) ∈ sides X ↔ ∃ w, Flag X x y w := by
  simp only [sides, mem_filter, mem_product, and_iff_right_iff_imp]
  exact fun ⟨_, h⟩ => ⟨h.1, h.2.1⟩

lemma mem_leaves {x y : ℂ} : (x, y) ∈ leaves X ↔ (∃ w, Flag X x y w) ∧ ¬ ∃ w, Flag X y x w := by
  simp only [leaves, mem_filter, mem_sides]

lemma sum_rot (g : ℂ → ℂ → ℂ → ℝ) :
    ∑ f ∈ flags X, g f.2.1 f.2.2 f.1 = ∑ f ∈ flags X, g f.1 f.2.1 f.2.2 := by
  refine sum_nbij' (fun f => (f.2.1, f.2.2, f.1)) (fun f => (f.2.2, f.1, f.2.1)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨x, y, w⟩ h; exact mem_flags.2 (mem_flags.1 h).rot
  · rintro ⟨x, y, w⟩ h; exact mem_flags.2 (mem_flags.1 h).rot.rot
  · rintro ⟨x, y, w⟩ _; rfl
  · rintro ⟨x, y, w⟩ _; rfl
  · rintro ⟨x, y, w⟩ _; rfl

lemma sum_sides (G : Generic X) (g : ℂ → ℂ → ℝ) :
    ∑ f ∈ flags X, g f.1 f.2.1 = ∑ e ∈ sides X, g e.1 e.2 := by
  refine sum_nbij (fun f => (f.1, f.2.1)) ?_ ?_ ?_ ?_
  · rintro ⟨x, y, w⟩ h; exact mem_sides.2 ⟨w, mem_flags.1 h⟩
  · rintro ⟨x, y, w⟩ h ⟨x', y', w'⟩ h' e
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    rw [(mem_flags.1 (mem_coe.1 h)).unique G (mem_flags.1 (mem_coe.1 h'))]
  · rintro ⟨x, y⟩ h
    obtain ⟨w, hw⟩ := mem_sides.1 (mem_coe.1 h)
    exact ⟨(x, y, w), mem_coe.2 (mem_flags.2 hw), rfl⟩
  · rintro ⟨x, y, w⟩ _; rfl

/-- Sides used in both directions contribute at most 0, so only the leaves count. -/
lemma chain_le (G : Generic X) (g k : ℂ → ℂ → ℝ)
    (h : ∀ x y, (∃ w, Flag X x y w) → (∃ w, Flag X y x w) → g x y + g y x ≤ 0)
    (h' : ∀ x y, (x, y) ∈ leaves X → g x y ≤ k x y) :
    ∑ f ∈ flags X, g f.1 f.2.1 ≤ ∑ e ∈ leaves X, k e.1 e.2 := by
  classical
  rw [sum_sides G, ← sum_filter_add_sum_filter_not (sides X) (fun e => ¬ ∃ w, Flag X e.2 e.1 w)]
  have h1 : ∑ e ∈ (sides X).filter (fun e => ¬ ∃ w, Flag X e.2 e.1 w), g e.1 e.2 ≤
      ∑ e ∈ leaves X, k e.1 e.2 := by
    have : (sides X).filter (fun e => ¬ ∃ w, Flag X e.2 e.1 w) = leaves X := by
      ext e; simp only [leaves, mem_filter]
    rw [this]; exact sum_le_sum fun e he => h' e.1 e.2 he
  have h2 : ∑ e ∈ (sides X).filter (fun e => ¬ ¬ ∃ w, Flag X e.2 e.1 w), g e.1 e.2 ≤ 0 := by
    have sw : ∑ e ∈ (sides X).filter (fun e => ¬ ¬ ∃ w, Flag X e.2 e.1 w), g e.1 e.2 =
        ∑ e ∈ (sides X).filter (fun e => ¬ ¬ ∃ w, Flag X e.2 e.1 w), g e.2 e.1 := by
      refine sum_nbij' Prod.swap Prod.swap ?_ ?_ ?_ ?_ ?_
      · rintro ⟨x, y⟩ h
        simp only [mem_filter, mem_sides, not_not, Prod.swap] at h ⊢; exact ⟨h.2, h.1⟩
      · rintro ⟨x, y⟩ h
        simp only [mem_filter, mem_sides, not_not, Prod.swap] at h ⊢; exact ⟨h.2, h.1⟩
      · rintro ⟨x, y⟩ _; rfl
      · rintro ⟨x, y⟩ _; rfl
      · rintro ⟨x, y⟩ _; rfl
    have : ∑ e ∈ (sides X).filter (fun e => ¬ ¬ ∃ w, Flag X e.2 e.1 w), (g e.1 e.2 + g e.2 e.1) ≤ 0 := by
      refine sum_nonpos ?_
      rintro ⟨x, y⟩ he
      simp only [mem_filter, mem_sides, not_not] at he
      exact h x y he.1 he.2
    rw [sum_add_distrib, ← sw] at this
    linarith
  linarith

lemma chain (G : Generic X) (g : ℂ → ℂ → ℝ)
    (h : ∀ x y, (∃ w, Flag X x y w) → (∃ w, Flag X y x w) → g x y + g y x = 0) :
    ∑ f ∈ flags X, g f.1 f.2.1 = ∑ e ∈ leaves X, g e.1 e.2 := by
  apply le_antisymm
  · exact chain_le G g g (fun x y a b => (h x y a b).le) (fun _ _ _ => le_rfl)
  · have := chain_le G (fun x y => -g x y) (fun x y => -g x y)
      (fun x y a b => by linarith [h x y a b]) (fun _ _ _ => le_rfl)
    simp only [sum_neg_distrib] at this
    linarith

/-- The leaves form closed curves. -/
lemma closed (G : Generic X) (g : ℂ → ℝ) : ∑ e ∈ leaves X, (g e.2 - g e.1) = 0 := by
  rw [← chain G (fun x y => g y - g x) (fun x y _ _ => by ring), sum_sub_distrib]
  have := sum_rot (X := X) (fun x _ _ => g x)
  rw [this, sub_self]

lemma sum_area (G : Generic X) :
    ∑ f ∈ flags X, crs (f.2.1 - f.1) (f.2.2 - f.1) = 3 * ∑ e ∈ leaves X, crs e.1 e.2 := by
  rw [← chain G crs (fun x y _ _ => by simp only [crs]; ring)]
  have h1 := sum_rot (X := X) (fun x y _ => crs x y)
  have h2 := sum_rot (X := X) (fun _ y w => crs y w)
  have : ∀ f ∈ flags X, crs (f.2.1 - f.1) (f.2.2 - f.1) = crs f.1 f.2.1 + crs f.2.1 f.2.2 + crs f.2.2 f.1 := by
    intro f _; simp only [crs, Complex.sub_re, Complex.sub_im]; ring
  rw [sum_congr rfl this, sum_add_distrib, sum_add_distrib, h2, h1]
  ring

/-- What is used about the leaves. -/
structure Star (X : Finset ℂ) : Prop where
  gen : Generic X
  ne : (flags X).Nonempty
  left : ∀ p q, (p, q) ∈ leaves X → 0 < crs p q
  front : ∀ p q, (p, q) ∈ leaves X → ∀ v ∈ X, 0 < crs p v → 0 < crs v q → 0 < crs (q - p) (v - p)

lemma Flag.ne_zero (G : Generic X) {x y w : ℂ} (h : Flag X x y w) : x ≠ 0 := by
  rintro rfl; exact G.line 0 h.1 y h.2.1 h.ne.symm (by simp [crs])

lemma Star.zero (S : Star X) {v : ℂ} (hv : v ∈ X) : v ≠ 0 := by
  rintro rfl
  obtain ⟨⟨x, y, w⟩, hf⟩ := S.ne
  have h := mem_flags.1 hf
  exact S.gen.line 0 hv x h.1 (h.ne_zero S.gen).symm (by simp [crs])

/-- No point of `X` lies strictly between the ends of a side. -/
lemma Flag.ang_ne {x y w v : ℂ} (h : Flag X x y w) (hv : v ∈ X) : ang v x y ≠ π := by
  apply ang_ne_pi
  by_cases e : crs (x - v) (y - v) = 0
  · right
    obtain ⟨s, _, _, h3⟩ := h.param
    have h4 := h3 v hv
    have e1 : crs (y - x) (v - x) = crs (x - v) (y - v) := by
      simp only [crs, Complex.sub_re, Complex.sub_im]; ring
    have e2 : dt (v - x) (v - y) = dt (x - v) (y - v) := by
      simp only [dt, Complex.sub_re, Complex.sub_im]; ring
    rw [e1, e, mul_zero, add_zero, e2] at h4; exact h4
  · exact Or.inl e

lemma cz (a b : ℂ) : crs (a - 0) (b - 0) = crs a b := by simp

lemma ang_zero_ne (G : Generic X) {x y : ℂ} (hx : x ∈ X) (hy : y ∈ X) (h : x ≠ y) : ang 0 x y ≠ π :=
  ang_ne_pi (Or.inl (by rw [cz]; exact G.line x hx y hy h))

/-- Three corners in the same circular order. -/
lemma rot_cases {x y w x' y' w' : ℂ} (h : 0 < crs (y - x) (w - x)) (h' : 0 < crs (y' - x') (w' - x'))
    (hx : x' = x ∨ x' = y ∨ x' = w) (hy : y' = x ∨ y' = y ∨ y' = w) (hw : w' = x ∨ w' = y ∨ w' = w) :
    (x', y', w') = (x, y, w) ∨ (x', y', w') = (y, w, x) ∨ (x', y', w') = (w, x, y) := by
  simp only [crs, Complex.sub_re, Complex.sub_im] at h h'
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;>
    first
    | (left; rfl)
    | (right; left; rfl)
    | (right; right; rfl)
    | (exfalso; linarith)

/-- The leaves go round the middle exactly once. -/
theorem turn (S : Star X) : ∑ e ∈ leaves X, ang 0 e.1 e.2 = 2 * π := by
  classical
  have G := S.gen
  have hp := pi_pos
  have h1 : ∑ e ∈ leaves X, ang 0 e.1 e.2 = ∑ f ∈ flags X, ang 0 f.1 f.2.1 :=
    (chain G (ang 0) (fun x y a _ => by
      obtain ⟨w, hw⟩ := a
      rw [ang_swap (ang_zero_ne G hw.1 hw.2.1 hw.ne.symm)]; ring)).symm
  have h2 : ∑ f ∈ flags X, around 0 f.1 f.2.1 f.2.2 = 3 * ∑ f ∈ flags X, ang 0 f.1 f.2.1 := by
    have a1 := sum_rot (X := X) (fun x y _ => ang 0 x y)
    have a2 := sum_rot (X := X) (fun _ y w => ang 0 y w)
    unfold around
    rw [sum_add_distrib, sum_add_distrib, a2, a1]; ring
  have h3 : ∀ x y w, Flag X x y w → around 0 x y w = 0 ∨ Inside 0 x y w := by
    intro x y w h
    exact around_cases (h.ne_zero G) (h.rot.ne_zero G) (h.rot.rot.ne_zero G) h.2.2.2.1
      (ang_zero_ne G h.1 h.2.1 h.ne.symm) (ang_zero_ne G h.2.1 h.2.2.1 h.rot.ne.symm)
      (ang_zero_ne G h.2.2.1 h.1 h.rot.rot.ne.symm)
  -- some leaf exists, since the total area is positive
  have h4 : 0 < ∑ e ∈ leaves X, ang 0 e.1 e.2 := by
    refine sum_pos (fun e he => (ang_pos (by rw [cz]; exact S.left e.1 e.2 he)).1) ?_
    by_contra hn
    have a := sum_area G
    rw [not_nonempty_iff_eq_empty.1 hn, sum_empty, mul_zero] at a
    exact (sum_pos (fun f hf => (mem_flags.1 hf).2.2.2.1) S.ne).ne' a
  rw [h1] at h4 ⊢
  -- so some good triangle contains the middle
  obtain ⟨⟨x, y, w⟩, hf, hin⟩ : ∃ f ∈ flags X, Inside 0 f.1 f.2.1 f.2.2 := by
    by_contra hn
    push Not at hn
    have : ∑ f ∈ flags X, around 0 f.1 f.2.1 f.2.2 = 0 :=
      sum_eq_zero fun f hf => (h3 _ _ _ (mem_flags.1 hf)).resolve_right (hn f hf)
    linarith
  have hF := mem_flags.1 hf
  simp only at hin
  have h5 : ∑ f ∈ flags X, around 0 f.1 f.2.1 f.2.2 =
      ∑ f ∈ ({(x, y, w), (y, w, x), (w, x, y)} : Finset (ℂ × ℂ × ℂ)), around 0 f.1 f.2.1 f.2.2 := by
    symm
    apply sum_subset
    · intro f hf'
      simp only [mem_insert, mem_singleton] at hf'
      rcases hf' with rfl | rfl | rfl
      · exact hf
      · exact mem_flags.2 hF.rot
      · exact mem_flags.2 hF.rot.rot
    · rintro ⟨x', y', w'⟩ hf' hn
      have hF' := mem_flags.1 hf'
      refine (h3 _ _ _ hF').resolve_right fun hin' => hn ?_
      have := rot_cases hF.2.2.2.1 hF'.2.2.2.1 (hF.same G hF' hin hin') (hF.same G hF'.rot hin hin'.rot)
        (hF.same G hF'.rot.rot hin hin'.rot.rot)
      simpa only [mem_insert, mem_singleton] using this
  have n1 : (x, y, w) ∉ ({(y, w, x), (w, x, y)} : Finset (ℂ × ℂ × ℂ)) := by
    simp only [mem_insert, mem_singleton, Prod.mk.injEq, not_or, not_and]
    exact ⟨fun e => absurd e hF.ne.symm, fun e => absurd e hF.ne'.2⟩
  have n2 : (y, w, x) ∉ ({(w, x, y)} : Finset (ℂ × ℂ × ℂ)) := by
    simp only [mem_singleton, Prod.mk.injEq, not_and]
    exact fun e => absurd e hF.ne'.1.symm
  rw [sum_insert n1, sum_insert n2, sum_singleton, around_inside hin, around_inside hin.rot,
    around_inside hin.rot.rot] at h5
  linarith

/-- The angles of the good triangles at `v`, as a sum over the leaves. -/
lemma angles_at (S : Star X) {v : ℂ} (hv : v ∈ X) :
    ∑ f ∈ flags X, (if f.1 = v then ang f.1 f.2.1 f.2.2 else 0) = ∑ e ∈ leaves X, ang v e.1 e.2 := by
  classical
  have G := S.gen
  rw [← chain G (ang v) (fun x y a _ => by obtain ⟨w, hw⟩ := a; rw [ang_swap (hw.ang_ne hv)]; ring)]
  have h2 : ∑ f ∈ flags X, around v f.1 f.2.1 f.2.2 = 3 * ∑ f ∈ flags X, ang v f.1 f.2.1 := by
    have a1 := sum_rot (X := X) (fun x y _ => ang v x y)
    have a2 := sum_rot (X := X) (fun _ y w => ang v y w)
    unfold around
    rw [sum_add_distrib, sum_add_distrib, a2, a1]; ring
  let g : ℂ → ℂ → ℂ → ℝ := fun x y w => if x = v then ang x y w else 0
  have h3 : ∀ f ∈ flags X, around v f.1 f.2.1 f.2.2 = g f.1 f.2.1 f.2.2 + g f.2.1 f.2.2 f.1 + g f.2.2 f.1 f.2.1 := by
    rintro ⟨x, y, w⟩ hf
    have h := mem_flags.1 hf
    have e1 := h.ne
    have e2 := h.rot.ne
    have e3 := h.rot.rot.ne
    simp only [g]
    by_cases hx : x = v
    · subst hx; simp [around, e1, e3.symm]
    by_cases hy : y = v
    · subst hy; simp [around, e2, e1.symm]
    by_cases hw : w = v
    · subst hw; simp [around, e3, e2.symm]
    simp only [hx, hy, hw, if_false, add_zero]
    refine (around_cases hx hy hw h.2.2.2.1 (h.ang_ne hv) (h.rot.ang_ne hv)
      (h.rot.rot.ang_ne hv)).resolve_right fun hin => ?_
    obtain ⟨c, c1, c2, _, c4⟩ := h.2.2.2.2
    linarith [hin.in_circle c1 c2, c4 v hv]
  have a1 := sum_rot (X := X) g
  have a2 := sum_rot (X := X) (fun x y w => g y w x)
  rw [sum_congr rfl h3, sum_add_distrib, sum_add_distrib, a2, a1] at h2
  have : ∑ f ∈ flags X, g f.1 f.2.1 f.2.2 = ∑ f ∈ flags X, ang v f.1 f.2.1 := by linarith
  exact this

lemma ang_opp_pos {v q : ℂ} (h : 0 < crs v q) : ang 0 (-v) q = ang 0 v q - π := by
  unfold ang
  have h1 : 0 < ((q - 0) * (starRingEnd ℂ) (v - 0)).im := by rw [mul_conj_im, cz]; exact h
  rw [← Complex.arg_neg_eq_arg_sub_pi_of_im_pos h1]; congr 1; simp

lemma ang_opp_neg {v q : ℂ} (h : crs v q < 0) : ang 0 (-v) q = ang 0 v q + π := by
  unfold ang
  have h1 : ((q - 0) * (starRingEnd ℂ) (v - 0)).im < 0 := by rw [mul_conj_im, cz]; exact h
  rw [← Complex.arg_neg_eq_arg_add_pi_of_im_neg h1]; congr 1; simp

lemma crs_swap (a b : ℂ) : crs b a = -crs a b := by simp only [crs]; ring

/-- If `v` is strictly between the directions of `p` and `q`. -/
lemma ang_between {p q v : ℂ} (h : 0 < crs p q) (h1 : 0 < crs p v) (h2 : 0 < crs v q) :
    ang 0 p q = ang 0 p v + ang 0 v q := by
  have hp := pi_pos
  have np : p ≠ 0 := by rintro rfl; simp [crs] at h
  have nq : q ≠ 0 := by rintro rfl; simp [crs] at h
  have nv : v ≠ 0 := by rintro rfl; simp [crs] at h1
  obtain ⟨k, hk⟩ := around_int (p := 0) np nv nq
  have a := ang_pos (p := 0) (x := p) (y := q) (by rw [cz]; exact h)
  have a1 := ang_pos (p := 0) (x := p) (y := v) (by rw [cz]; exact h1)
  have a2 := ang_pos (p := 0) (x := v) (y := q) (by rw [cz]; exact h2)
  have s : ang 0 q p = -ang 0 p q := ang_swap a.2.ne
  unfold around at hk
  rw [s] at hk
  have k1 : (-1 : ℝ) < k := by by_contra hh; push Not at hh; nlinarith
  have k2 : (k : ℝ) < 1 := by by_contra hh; push Not at hh; nlinarith
  have k3 : k = 0 := by
    have h1' : -1 < k := by exact_mod_cast k1
    have h2' : k < 1 := by exact_mod_cast k2
    omega
  rw [k3] at hk; simp at hk; linarith

open Classical in
/-- `1` if `v` lies strictly between the directions of `p` and `q`. -/
noncomputable def btw (v p q : ℂ) : ℝ := if 0 < crs p v ∧ 0 < crs v q then 1 else 0

open Classical in
/-- Each point of `X` is passed once: it is in front of one leaf, or an end of two. -/
lemma passed (S : Star X) {v : ℂ} (hv : v ∈ X) :
    ∑ e ∈ leaves X, (2 * btw v e.1 e.2 + (if v = e.1 then 1 else 0) + (if v = e.2 then 1 else 0)) = 2 := by
  have G := S.gen
  have hp := pi_pos
  let g : ℂ → ℝ := fun z => if z = v then 0 else ang 0 (-v) z
  have key : ∀ e ∈ leaves X, ang 0 e.1 e.2 = (g e.2 - g e.1) +
      π * (2 * btw v e.1 e.2 + (if v = e.1 then 1 else 0) + (if v = e.2 then 1 else 0)) := by
    rintro ⟨p, q⟩ he
    obtain ⟨⟨w, hw⟩, _⟩ := mem_leaves.1 he
    have hl := S.left p q he
    simp only [g]
    by_cases h1 : v = p
    · subst h1
      have : btw v v q = 0 := by simp [btw, crs]; intro h; linarith
      rw [this, if_neg hw.ne, if_pos rfl, if_pos rfl, if_neg hw.ne.symm, ang_opp_pos hl]; ring
    by_cases h2 : v = q
    · subst h2
      have : btw v p v = 0 := by simp [btw, crs]; intro h; linarith
      have hl' : crs v p < 0 := by rw [crs_swap]; linarith
      rw [this, if_neg hw.ne.symm, if_pos rfl, if_neg hw.ne, if_pos rfl, ang_opp_neg hl',
        ang_swap (ang_zero_ne G hw.1 hw.2.1 hw.ne.symm)]; ring
    rw [if_neg (Ne.symm h1), if_neg (Ne.symm h2), if_neg h1, if_neg h2]
    by_cases h3 : 0 < crs p v ∧ 0 < crs v q
    · have : btw v p q = 1 := by simp [btw, h3]
      have hl' : crs v p < 0 := by rw [crs_swap]; linarith [h3.1]
      rw [this, ang_between hl h3.1 h3.2, ang_opp_pos h3.2, ang_opp_neg hl',
        ang_swap (ang_zero_ne G hw.1 hv (Ne.symm h1))]; ring
    · have : btw v p q = 0 := by simp only [btw, h3, if_false]
      rw [this, ang_split hl (G.line p hw.1 v hv (Ne.symm h1)) (G.line v hv q hw.2.1 h2) h3]; ring
  have := turn S
  rw [sum_congr rfl key, sum_add_distrib, closed G g, ← mul_sum] at this
  have h : π * (∑ e ∈ leaves X, (2 * btw v e.1 e.2 + (if v = e.1 then 1 else 0) + (if v = e.2 then 1 else 0)) - 2) = 0 := by
    linarith
  rcases mul_eq_zero.1 h with h | h
  · exact absurd h hp.ne'
  · linarith

open Classical in
/-- The angle at `v`: a full turn, less what the leaves ending at `v` take away. -/
lemma angle_at (S : Star X) {v : ℂ} (hv : v ∈ X) :
    ∑ f ∈ flags X, (if f.1 = v then ang f.1 f.2.1 f.2.2 else 0) =
      2 * π - ∑ e ∈ leaves X, ((if v = e.1 then π - ang e.1 e.2 0 else 0) +
        (if v = e.2 then π - ang e.2 0 e.1 else 0)) := by
  have G := S.gen
  have v0 := S.zero hv
  rw [angles_at S hv]
  have key : ∀ e ∈ leaves X, ang v e.1 e.2 = (ang v 0 e.2 - ang v 0 e.1) + π * (2 * btw v e.1 e.2 +
      (if v = e.1 then 1 else 0) + (if v = e.2 then 1 else 0)) -
        ((if v = e.1 then π - ang e.1 e.2 0 else 0) + (if v = e.2 then π - ang e.2 0 e.1 else 0)) := by
    rintro ⟨p, q⟩ he
    obtain ⟨⟨w, hw⟩, _⟩ := mem_leaves.1 he
    have hl := S.left p q he
    have c1 : ∀ z, crs (0 - v) (z - v) = crs z v := by
      intro z; simp only [crs, Complex.sub_re, Complex.sub_im, Complex.zero_re, Complex.zero_im]; ring
    have c2 : ∀ z, crs (z - v) (0 - v) = crs v z := by
      intro z; simp only [crs, Complex.sub_re, Complex.sub_im, Complex.zero_re, Complex.zero_im]; ring
    have a0 : ∀ z ∈ X, z ≠ v → ang v 0 z ≠ π := fun z hz h =>
      ang_ne_pi (Or.inl (by rw [c1]; exact G.line z hz v hv h))
    simp only
    by_cases h1 : v = p
    · subst h1
      have : btw v v q = 0 := by simp [btw, crs]; intro h; linarith
      rw [this, if_pos rfl, if_neg hw.ne.symm, if_pos rfl, if_neg hw.ne.symm, ang_left, ang_right,
        ang_swap (a0 q hw.2.1 hw.ne)]; ring
    by_cases h2 : v = q
    · subst h2
      have : btw v p v = 0 := by simp [btw, crs]; intro h; linarith
      rw [this, if_neg hw.ne, if_pos rfl, if_neg hw.ne, if_pos rfl, ang_right, ang_right]; ring
    rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2]
    have s := ang_swap (a0 q hw.2.1 (Ne.symm h2))
    have s' : ang v q 0 ≠ π := ang_ne_pi (Or.inl (by rw [c2]; exact G.line v hv q hw.2.1 h2))
    have ar : crs (p - v) (q - v) = crs (q - p) (v - p) := by
      simp only [crs, Complex.sub_re, Complex.sub_im]; ring
    by_cases h3 : 0 < crs p v ∧ 0 < crs v q
    · have : btw v p q = 1 := by simp [btw, h3]
      have hin : Inside v 0 p q :=
        ⟨by rw [c1]; exact h3.1, by rw [ar]; exact S.front p q he v hv h3.1 h3.2, by rw [c2]; exact h3.2⟩
      have := around_inside hin
      unfold around at this
      rw [‹btw v p q = 1›]; linarith
    · have : btw v p q = 0 := by simp only [btw, h3, if_false]
      have h4 := (around_cases (p := v) (x := 0) (y := p) (w := q) v0.symm (Ne.symm h1) (Ne.symm h2)
        (by simpa using hl) (a0 p hw.1 (Ne.symm h1)) (hw.ang_ne hv) s').resolve_right
          (fun hin => h3 ⟨by rw [← c1]; exact hin.1, by rw [← c2]; exact hin.2.2⟩)
      unfold around at h4
      rw [‹btw v p q = 0›]; linarith
  rw [sum_congr rfl key, sum_sub_distrib, sum_add_distrib, closed G (ang v 0), ← mul_sum, passed S hv]
  ring

/-- At most a full turn at each point. -/
lemma angle_at_le (S : Star X) {v : ℂ} (hv : v ∈ X) :
    ∑ f ∈ flags X, (if f.1 = v then ang f.1 f.2.1 f.2.2 else 0) ≤ 2 * π := by
  classical
  rw [angle_at S hv]
  have : 0 ≤ ∑ e ∈ leaves X, ((if v = e.1 then π - ang e.1 e.2 0 else 0) +
      (if v = e.2 then π - ang e.2 0 e.1 else 0)) := by
    refine sum_nonneg fun e _ => add_nonneg ?_ ?_ <;> split_ifs <;>
      linarith [ang_le e.1 e.2 0, ang_le e.2 0 e.1]
  linarith

/-- **The count.** Every good triangle is listed three times in `flags X`. -/
theorem count (S : Star X) : ((flags X).card : ℝ) = 3 * (2 * X.card - (leaves X).card - 2) := by
  classical
  have G := S.gen
  have hp := pi_pos
  have h1 : 3 * ∑ f ∈ flags X, ang f.1 f.2.1 f.2.2 = (flags X).card * π := by
    have a1 := sum_rot (X := X) ang
    have a2 := sum_rot (X := X) (fun x y w => ang y w x)
    have : ∑ f ∈ flags X, (ang f.1 f.2.1 f.2.2 + ang f.2.1 f.2.2 f.1 + ang f.2.2 f.1 f.2.1) =
        (flags X).card * π := by
      rw [sum_congr rfl (fun f hf => triangle_sum (mem_flags.1 hf).2.2.2.1), sum_const, nsmul_eq_mul]
    rw [sum_add_distrib, sum_add_distrib, a2, a1] at this
    linarith
  have h2 : ∑ f ∈ flags X, ang f.1 f.2.1 f.2.2 =
      ∑ v ∈ X, ∑ f ∈ flags X, (if f.1 = v then ang f.1 f.2.1 f.2.2 else 0) := by
    rw [sum_comm]
    refine sum_congr rfl fun f hf => ?_
    rw [sum_ite_eq, if_pos (mem_flags.1 hf).1]
  have h3 : ∑ v ∈ X, ∑ e ∈ leaves X, ((if v = e.1 then π - ang e.1 e.2 0 else 0) +
      (if v = e.2 then π - ang e.2 0 e.1 else 0)) = ∑ e ∈ leaves X, (π + ang 0 e.1 e.2) := by
    rw [sum_comm]
    refine sum_congr rfl ?_
    rintro ⟨p, q⟩ he
    obtain ⟨⟨w, hw⟩, _⟩ := mem_leaves.1 he
    rw [sum_add_distrib, sum_ite_eq', if_pos hw.1, sum_ite_eq', if_pos hw.2.1]
    have := triangle_sum (x := 0) (y := p) (w := q) (by rw [cz]; exact S.left p q he)
    simp only; linarith
  rw [h2, sum_congr rfl (fun v hv => angle_at S hv), sum_sub_distrib, h3, sum_const, sum_add_distrib,
    sum_const, turn S, nsmul_eq_mul, nsmul_eq_mul] at h1
  have : π * (((flags X).card : ℝ) - 3 * (2 * X.card - (leaves X).card - 2)) = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h hp.ne'
  · linarith

end CirclePacking.Turning
