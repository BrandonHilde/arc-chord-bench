import CirclePacking.Basic

/-!
# General facts about packing unit circles in a circle, valid for every number of circles

Write `b = r - 1` for the largest distance a centre can have from the middle.

* `two_le_dist_push` (pushing out): a centre at distance at least `b - 4/b` from the middle can be moved
  straight out to the wall without coming closer than `2` to any other centre.
* `Packable.normalize`: so every packing can be rearranged, in the same outer circle, so that each
  centre is on the wall, or at the middle, or closer than `b - 4/b` to the middle.
* `wall_count`: centres on the wall each need an angle `2 arcsin (1/b)`, so at most
  `π / arcsin (1/b)` of them fit.
* `angle_budget`: arcs round the middle that do not overlap have total length at most a full turn.
* `packable_iff_ring`, `packable_seven_iff`, `packable_eight_iff`, `packable_nine_iff`: the best
  radius for 2 to 9 circles, as consequences of the facts above.
-/

namespace CirclePacking

open Real

/-- Pushing out. If `p` is at distance at least `b - 4/b` from the middle (written without division
as `b² - 4 ≤ b ‖p‖`), then moving `p` straight out to distance `b` keeps it at distance at least `2`
from any `y` with `‖y‖ ≤ b`. -/
theorem two_le_dist_push {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {b : ℝ} {p y : E} (hp : 0 < ‖p‖) (hpb : ‖p‖ ≤ b) (hq : b ^ 2 - 4 ≤ b * ‖p‖)
    (hy : ‖y‖ ≤ b) (hd : 2 ≤ dist p y) : 2 ≤ dist ((b / ‖p‖) • p) y := by
  have hb : 0 < b := lt_of_lt_of_le hp hpb
  have h1 : 4 ≤ ‖p‖ ^ 2 - 2 * inner ℝ p y + ‖y‖ ^ 2 := by
    have h : (2 : ℝ) ^ 2 ≤ dist p y ^ 2 := pow_le_pow_left₀ (by norm_num) hd 2
    rw [dist_eq_norm, norm_sub_sq_real] at h
    linarith
  have h2 : ‖y‖ ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (norm_nonneg y) hy 2
  have h3 : 0 ≤ ‖p‖ * b + ‖p‖ ^ 2 - 2 * inner ℝ p y := by nlinarith
  have h4 : 0 ≤ (b - ‖p‖) * (‖p‖ * b + ‖p‖ ^ 2 - 2 * inner ℝ p y) :=
    mul_nonneg (by linarith) h3
  have h5 : 0 ≤ ‖p‖ * (‖p‖ ^ 2 - 2 * inner ℝ p y + ‖y‖ ^ 2 - 4) :=
    mul_nonneg hp.le (by linarith)
  have h6 : 0 ≤ ‖p‖ * b ^ 2 - 2 * b * inner ℝ p y + ‖p‖ * ‖y‖ ^ 2 - 4 * ‖p‖ := by
    nlinarith
  have hnorm : ‖(b / ‖p‖) • p‖ = b := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hb hp), div_mul_cancel₀ _ hp.ne']
  have key : 4 ≤ ‖(b / ‖p‖) • p - y‖ ^ 2 := by
    rw [norm_sub_sq_real, hnorm, real_inner_smul_left]
    have h7 : b ^ 2 - 2 * (b / ‖p‖ * inner ℝ p y) + ‖y‖ ^ 2 - 4
        = (‖p‖ * b ^ 2 - 2 * b * inner ℝ p y + ‖p‖ * ‖y‖ ^ 2 - 4 * ‖p‖) / ‖p‖ := by
      field_simp
    have h8 := div_nonneg h6 hp.le
    linarith
  rw [dist_eq_norm]
  nlinarith [norm_nonneg ((b / ‖p‖) • p - y)]

/-- The plane. -/
abbrev Pt := EuclideanSpace ℝ (Fin 2)

open scoped Classical in
/-- Centres that are neither on the wall nor at the middle nor within `b - 4/b` of the middle. -/
private noncomputable def bad (b : ℝ) {k : ℕ} (c : Fin k → Pt) : Finset (Fin k) :=
  Finset.univ.filter fun i => 0 < ‖c i‖ ∧ ‖c i‖ < b ∧ b ^ 2 - 4 ≤ b * ‖c i‖

private theorem mem_bad {b : ℝ} {k : ℕ} {c : Fin k → Pt} {i : Fin k} :
    i ∈ bad b c ↔ 0 < ‖c i‖ ∧ ‖c i‖ < b ∧ b ^ 2 - 4 ≤ b * ‖c i‖ := by
  simp [bad]

private theorem normalize_aux {b : ℝ} (hb : 0 < b) {k : ℕ} : ∀ (N : ℕ) (c : Fin k → Pt),
    (∀ i, ‖c i‖ ≤ b) → (∀ i j, i ≠ j → 2 ≤ dist (c i) (c j)) → (bad b c).card ≤ N →
    ∃ c' : Fin k → Pt, (∀ i, ‖c' i‖ ≤ b) ∧ (∀ i j, i ≠ j → 2 ≤ dist (c' i) (c' j)) ∧
      ∀ i, ‖c' i‖ = b ∨ c' i = 0 ∨ b * ‖c' i‖ < b ^ 2 - 4 := by
  intro N
  induction N with
  | zero =>
    intro c h1 h2 h3
    refine ⟨c, h1, h2, fun i => ?_⟩
    have hi : i ∉ bad b c := by
      have h : bad b c = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp h3)
      simp [h]
    by_contra hcon
    push Not at hcon
    obtain ⟨ha, hb0, hc⟩ := hcon
    exact hi (mem_bad.mpr ⟨norm_pos_iff.mpr hb0, lt_of_le_of_ne (h1 i) ha, hc⟩)
  | succ N ih =>
    intro c h1 h2 h3
    by_cases hempty : bad b c = ∅
    · exact ih c h1 h2 (by simp [hempty])
    · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      obtain ⟨hpos, hlt, hq⟩ := mem_bad.mp hi
      have hnorm : ‖(b / ‖c i‖) • c i‖ = b := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hb hpos), div_mul_cancel₀ _ hpos.ne']
      refine ih (Function.update c i ((b / ‖c i‖) • c i)) ?_ ?_ ?_
      · intro j
        by_cases hj : j = i
        · subst hj; rw [Function.update_self, hnorm]
        · rw [Function.update_of_ne hj]; exact h1 j
      · intro j l hjl
        by_cases hj : j = i
        · subst hj
          have hl : l ≠ j := fun h => hjl h.symm
          rw [Function.update_self, Function.update_of_ne hl]
          exact two_le_dist_push hpos hlt.le hq (h1 l) (h2 j l hjl)
        · by_cases hl : l = i
          · subst hl
            rw [Function.update_self, Function.update_of_ne hj, dist_comm]
            exact two_le_dist_push hpos hlt.le hq (h1 j) (h2 l j (Ne.symm hjl))
          · rw [Function.update_of_ne hj, Function.update_of_ne hl]; exact h2 j l hjl
      · have hsub : bad b (Function.update c i ((b / ‖c i‖) • c i)) ⊆ (bad b c).erase i := by
          intro j hj
          have hj' := mem_bad.mp hj
          by_cases hji : j = i
          · subst hji
            rw [Function.update_self, hnorm] at hj'
            exact absurd hj'.2.1 (lt_irrefl _)
          · rw [Function.update_of_ne hji] at hj'
            exact Finset.mem_erase.mpr ⟨hji, mem_bad.mpr hj'⟩
        have h := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hi] at h
        omega

/-- Every packing can be rearranged inside the same outer circle so that each centre is on the wall,
or at the middle, or strictly closer than `b - 4/b` to the middle (written `b ‖c‖ < b² - 4`). -/
theorem Packable.normalize {b : ℝ} {k : ℕ} (hb : 0 < b) (h : Packable (b + 1) k) :
    ∃ c : Fin k → Pt, (∀ i, ‖c i‖ ≤ b) ∧ (∀ i j, i ≠ j → 2 ≤ dist (c i) (c j)) ∧
      ∀ i, ‖c i‖ = b ∨ c i = 0 ∨ b * ‖c i‖ < b ^ 2 - 4 := by
  obtain ⟨c, h1, h2⟩ := h
  exact normalize_aux hb _ c (fun i => by linarith [h1 i]) h2 le_rfl

/-! ## Counting the circles on the wall -/

/-- Numbers that are pairwise at least `α` apart: among `n + 1` of them, two differ by at least
`n α`. -/
theorem spread_of_sep {ι : Type*} [DecidableEq ι] (a : ι → ℝ) {α : ℝ} :
    ∀ (n : ℕ) (s : Finset ι), s.card = n + 1 →
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → α ≤ |a i - a j|) →
      ∃ i ∈ s, ∃ j ∈ s, (n : ℝ) * α ≤ a j - a i := by
  intro n
  induction n with
  | zero =>
    intro s hs _
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
    exact ⟨i, hi, i, hi, by simp⟩
  | succ n ih =>
    intro s hs hsep
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨t, ht, hmax⟩ := Finset.exists_max_image s a hne
    have hcard : (s.erase t).card = n + 1 := by
      rw [Finset.card_erase_of_mem ht]; omega
    obtain ⟨i, hi, j, hj, hij⟩ := ih (s.erase t) hcard
      (fun i hi j hj h => hsep i (Finset.mem_of_mem_erase hi) j (Finset.mem_of_mem_erase hj) h)
    refine ⟨i, Finset.mem_of_mem_erase hi, t, ht, ?_⟩
    have hjt : j ≠ t := Finset.ne_of_mem_erase hj
    have h1 := hsep t ht j (Finset.mem_of_mem_erase hj) (Ne.symm hjt)
    have h2 := hmax j (Finset.mem_of_mem_erase hj)
    rw [abs_of_nonneg (by linarith)] at h1
    have h3 : ((n + 1 : ℕ) : ℝ) * α = (n : ℝ) * α + α := by push_cast; ring
    rw [h3]
    linarith

/-- Two directions whose cosine of the difference is at most `1 - 2/b²` are at least
`2 arcsin (1/b)` apart, measured either way round. -/
theorem angle_sep {b : ℝ} (hb : 1 ≤ b) {a₁ a₂ : ℝ} (h₁ : -π < a₁) (h₁' : a₁ ≤ π) (h₂ : -π < a₂)
    (h₂' : a₂ ≤ π) (hcos : cos (a₁ - a₂) ≤ 1 - 2 / b ^ 2) :
    2 * arcsin (1 / b) ≤ |a₁ - a₂| ∧ |a₁ - a₂| ≤ 2 * π - 2 * arcsin (1 / b) := by
  have hb0 : 0 < b := by linarith
  have ht0 : 0 ≤ 1 / b := by positivity
  have ht1 : 1 / b ≤ 1 := by rw [div_le_one hb0]; exact hb
  have hA0 : 0 ≤ arcsin (1 / b) := arcsin_nonneg.mpr ht0
  have hA1 : arcsin (1 / b) ≤ π / 2 := arcsin_le_pi_div_two _
  have hcosα : cos (2 * arcsin (1 / b)) = 1 - 2 / b ^ 2 := by
    rw [cos_two_mul, cos_sq', sin_arcsin (by linarith) ht1]
    field_simp
    ring
  have hd : cos |a₁ - a₂| ≤ cos (2 * arcsin (1 / b)) := by rw [cos_abs, hcosα]; exact hcos
  have hd0 : 0 ≤ |a₁ - a₂| := abs_nonneg _
  have hd2 : |a₁ - a₂| < 2 * π := by rw [abs_lt]; constructor <;> linarith
  constructor
  · by_contra hlt
    push Not at hlt
    have := cos_lt_cos_of_nonneg_of_le_pi hd0 (by linarith) hlt
    linarith
  · by_contra hlt
    push Not at hlt
    have h := cos_lt_cos_of_nonneg_of_le_pi (x := 2 * π - |a₁ - a₂|) (y := 2 * arcsin (1 / b))
      (by linarith) (by linarith) (by linarith)
    rw [cos_two_pi_sub] at h
    linarith

theorem norm_sq_pt (p : Pt) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _),
    Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]

theorem dist_sq_pt (p q : Pt) : dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [dist_eq_norm, norm_sq_pt]
  simp

/-- The direction of a point, as an angle in `(-π, π]`. -/
noncomputable def ang (p : Pt) : ℝ := Complex.arg ⟨p 0, p 1⟩

theorem ang_spec {b : ℝ} (hb : 0 < b) {p : Pt} (hp : ‖p‖ = b) :
    p 0 = b * cos (ang p) ∧ p 1 = b * sin (ang p) ∧ -π < ang p ∧ ang p ≤ π := by
  have hsq : p 0 ^ 2 + p 1 ^ 2 = b ^ 2 := by rw [← norm_sq_pt, hp]
  have hz2 : ‖(⟨p 0, p 1⟩ : ℂ)‖ ^ 2 = b ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_mk]; linarith
  have hz : ‖(⟨p 0, p 1⟩ : ℂ)‖ = b := by
    rw [← Real.sqrt_sq (norm_nonneg (⟨p 0, p 1⟩ : ℂ)), hz2, Real.sqrt_sq hb.le]
  have hne : (⟨p 0, p 1⟩ : ℂ) ≠ 0 := by
    intro h; rw [h, norm_zero] at hz; linarith
  refine ⟨?_, ?_, Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
  · unfold ang; rw [Complex.cos_arg hne, hz]; field_simp
  · unfold ang; rw [Complex.sin_arg, hz]; field_simp

/-- Centres on the wall each need an angle `2 arcsin (1/b)`. -/
theorem wall_count {b : ℝ} (hb : 1 ≤ b) {k : ℕ} (c : Fin k → Pt) (s : Finset (Fin k))
    (hw : ∀ i ∈ s, ‖c i‖ = b) (hsep : ∀ i j, i ≠ j → 2 ≤ dist (c i) (c j)) :
    (s.card : ℝ) * (2 * arcsin (1 / b)) ≤ 2 * π := by
  have hb0 : 0 < b := by linarith
  have hA0 : 0 ≤ arcsin (1 / b) := arcsin_nonneg.mpr (by positivity)
  have hA1 : arcsin (1 / b) ≤ π / 2 := arcsin_le_pi_div_two _
  rcases Nat.eq_zero_or_pos s.card with h0 | hpos
  · rw [h0]; simp; positivity
  obtain ⟨n, hn⟩ : ∃ n, s.card = n + 1 := ⟨s.card - 1, by omega⟩
  have hpair : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      2 * arcsin (1 / b) ≤ |ang (c i) - ang (c j)| ∧
        |ang (c i) - ang (c j)| ≤ 2 * π - 2 * arcsin (1 / b) := by
    intro i hi j hj hij
    obtain ⟨hx, hy, hl, hu⟩ := ang_spec hb0 (hw i hi)
    obtain ⟨hx', hy', hl', hu'⟩ := ang_spec hb0 (hw j hj)
    apply angle_sep hb hl hu hl' hu'
    have hd : (2 : ℝ) ^ 2 ≤ dist (c i) (c j) ^ 2 := pow_le_pow_left₀ (by norm_num) (hsep i j hij) 2
    rw [dist_sq_pt, hx, hy, hx', hy'] at hd
    rw [cos_sub]
    have e1 := sin_sq_add_cos_sq (ang (c i))
    have e2 := sin_sq_add_cos_sq (ang (c j))
    have hb2 : 0 < b ^ 2 := by positivity
    have key : b ^ 2 * (cos (ang (c i)) * cos (ang (c j)) + sin (ang (c i)) * sin (ang (c j)))
        ≤ b ^ 2 - 2 := by nlinarith
    have : cos (ang (c i)) * cos (ang (c j)) + sin (ang (c i)) * sin (ang (c j))
        ≤ (b ^ 2 - 2) / b ^ 2 := by
      rw [le_div_iff₀ hb2]; linarith
    have e3 : (b ^ 2 - 2) / b ^ 2 = 1 - 2 / b ^ 2 := by field_simp
    linarith
  obtain ⟨i, hi, j, hj, hij⟩ := spread_of_sep (fun i => ang (c i)) n s hn
    (fun i hi j hj h => (hpair i hi j hj h).1)
  rw [hn]
  have h3 : ((n + 1 : ℕ) : ℝ) * (2 * arcsin (1 / b)) = (n : ℝ) * (2 * arcsin (1 / b))
      + 2 * arcsin (1 / b) := by push_cast; ring
  rw [h3]
  by_cases hji : j = i
  · subst hji
    simp only [sub_self] at hij
    linarith [pi_pos]
  · have h4 := (hpair j hj i hi hji).2
    have h5 := le_abs_self (ang (c j) - ang (c i))
    linarith

/-! ## Consequences for small numbers of circles -/

/-- If the outer circle has radius less than `3`, every one of `n ≥ 2` circles can be put on the
wall, so the wall count applies to all of them. -/
theorem card_mul_arcsin_le {b : ℝ} {n : ℕ} (hn : 2 ≤ n) (hb2 : b < 2)
    (h : Packable (b + 1) n) : (n : ℝ) * (2 * arcsin (1 / b)) ≤ 2 * π := by
  have hb1 : 1 ≤ b := by
    obtain ⟨c, h1, h2⟩ := h
    have hd := h2 ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.ext_iff])
    have := dist_le_norm_add_norm (c ⟨0, by omega⟩) (c ⟨1, by omega⟩)
    linarith [h1 ⟨0, by omega⟩, h1 ⟨1, by omega⟩]
  have hb0 : 0 < b := by linarith
  obtain ⟨c, h1, h2, h3⟩ := h.normalize hb0
  have hall : ∀ i ∈ (Finset.univ : Finset (Fin n)), ‖c i‖ = b := by
    intro i _
    rcases h3 i with h | h | h
    · exact h
    · exfalso
      obtain ⟨j, hj⟩ : ∃ j : Fin n, j ≠ i := by
        by_cases hi : i = ⟨0, by omega⟩
        · exact ⟨⟨1, by omega⟩, by rw [hi]; simp [Fin.ext_iff]⟩
        · exact ⟨⟨0, by omega⟩, fun h => hi h.symm⟩
      have hd := h2 i j (Ne.symm hj)
      rw [h, dist_zero_left] at hd
      linarith [h1 j]
    · exfalso
      have : 0 ≤ b * ‖c i‖ := mul_nonneg hb0.le (norm_nonneg _)
      nlinarith
  have := wall_count hb1 c Finset.univ hall h2
  simpa using this

/-- For `2 ≤ n ≤ 6`, `n` unit circles need an outer circle of radius at least `1 + 1 / sin (π/n)`. -/
theorem ring_lower_bound {r : ℝ} {n : ℕ} (hn : 2 ≤ n) (hn6 : n ≤ 6) (h : Packable r n) :
    1 + 1 / sin (π / n) ≤ r := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnR6 : (n : ℝ) ≤ 6 := by exact_mod_cast hn6
  have hn0 : (0 : ℝ) < n := by linarith
  have hx1 : π / n ≤ π / 2 := div_le_div_of_nonneg_left pi_pos.le (by norm_num) hnR
  have hx6 : π / 6 ≤ π / n := div_le_div_of_nonneg_left pi_pos.le hn0 hnR6
  have hx0 : 0 < π / n := div_pos pi_pos hn0
  have hs6 : 1 / 2 ≤ sin (π / n) := by
    rw [← sin_pi_div_six]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) hx1 hx6
  have hs0 : 0 < sin (π / n) := by linarith
  by_cases hb2 : r - 1 < 2
  · have h' : Packable ((r - 1) + 1) n := by simpa using h
    have hcount := card_mul_arcsin_le hn hb2 h'
    have hb1 : 1 ≤ r - 1 := by
      obtain ⟨c, h1, h2⟩ := h
      have hd := h2 ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.ext_iff])
      have := dist_le_norm_add_norm (c ⟨0, by omega⟩) (c ⟨1, by omega⟩)
      linarith [h1 ⟨0, by omega⟩, h1 ⟨1, by omega⟩]
    have hb0 : 0 < r - 1 := by linarith
    have hA : arcsin (1 / (r - 1)) ≤ π / n := by
      rw [le_div_iff₀ hn0]; nlinarith
    have ht1 : 1 / (r - 1) ≤ 1 := by rw [div_le_one hb0]; exact hb1
    have hsin : 1 / (r - 1) ≤ sin (π / n) := by
      have := sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [arcsin_nonneg.mpr (show (0 : ℝ) ≤ 1 / (r - 1) by positivity), pi_pos]) hx1 hA
      rwa [sin_arcsin (by linarith [show (0 : ℝ) ≤ 1 / (r - 1) by positivity]) ht1] at this
    have : 1 / sin (π / n) ≤ r - 1 := by
      rw [div_le_iff₀ hs0]
      have := (div_le_iff₀ hb0).mp hsin
      linarith
    linarith
  · push Not at hb2
    have : 1 / sin (π / n) ≤ 2 := by
      rw [div_le_iff₀ hs0]; linarith
    linarith

/-- Seven unit circles need an outer circle of radius at least `3`. -/
theorem seven_lower_bound {r : ℝ} (h : Packable r 7) : 3 ≤ r := by
  by_contra hlt
  push Not at hlt
  have hb2 : r - 1 < 2 := by linarith
  have h' : Packable ((r - 1) + 1) 7 := by simpa using h
  have hcount := card_mul_arcsin_le (by norm_num) hb2 h'
  have hb1 : 1 ≤ r - 1 := by
    obtain ⟨c, h1, h2⟩ := h
    have hd := h2 0 1 (by decide)
    have := dist_le_norm_add_norm (c 0) (c 1)
    linarith [h1 0, h1 1]
  have hb0 : 0 < r - 1 := by linarith
  have ht0 : (0 : ℝ) ≤ 1 / (r - 1) := by positivity
  have ht1 : 1 / (r - 1) ≤ 1 := by rw [div_le_one hb0]; exact hb1
  have hA : arcsin (1 / (r - 1)) ≤ π / 7 := by
    push_cast at hcount
    linarith
  have hlt6 : π / 7 < π / 6 := by
    have := pi_pos
    linarith
  have hsin : sin (arcsin (1 / (r - 1))) < sin (π / 6) :=
    sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [arcsin_nonneg.mpr ht0, pi_pos])
      (by linarith [pi_pos]) (by linarith)
  rw [sin_arcsin (by linarith) ht1, sin_pi_div_six] at hsin
  have : 2 < r - 1 := by
    rw [div_lt_iff₀ hb0] at hsin
    linarith
  linarith

theorem sin_pi_div_seven_gt : (2 : ℝ) / 5 < sin (π / 7) := by
  have h1 := pi_gt_d2
  have h2 := pi_lt_d2
  have hx0 : 0 < π / 7 := by positivity
  have hx1 : π / 7 ≤ 0.45 := by linarith
  have h3 := sin_gt_sub_cube hx0
  have h4 : (π / 7) ^ 3 ≤ (0.45 : ℝ) ^ 3 := pow_le_pow_left₀ hx0.le hx1 3
  have h5 : (0.45 : ℝ) ^ 3 = 0.091125 := by norm_num
  rw [h5] at h4
  linarith

/-- Eight unit circles need an outer circle of radius at least `1 + 1 / sin (π/7)`: with a smaller
one, at most six circles fit on the wall, and the other two would both be closer than `1` to the
middle. -/
theorem eight_lower_bound {r : ℝ} (h : Packable r 8) : 1 + 1 / sin (π / 7) ≤ r := by
  by_contra hlt
  push Not at hlt
  have hs := sin_pi_div_seven_gt
  have hs0 : 0 < sin (π / 7) := by linarith
  have hb1 : 1 ≤ r - 1 := by
    obtain ⟨c, h1, h2⟩ := h
    have hd := h2 0 1 (by decide)
    have := dist_le_norm_add_norm (c 0) (c 1)
    linarith [h1 0, h1 1]
  have hb0 : 0 < r - 1 := by linarith
  have hbs : (r - 1) * sin (π / 7) < 1 := by
    have h : r - 1 < 1 / sin (π / 7) := by linarith
    rwa [lt_div_iff₀ hs0] at h
  have hb52 : r - 1 < 5 / 2 := by nlinarith
  have h' : Packable ((r - 1) + 1) 8 := by simpa using h
  obtain ⟨c, h1, h2, h3⟩ := h'.normalize hb0
  have ht0 : (0 : ℝ) ≤ 1 / (r - 1) := by positivity
  have ht1 : 1 / (r - 1) ≤ 1 := by rw [div_le_one hb0]; exact hb1
  have hA : π / 7 < arcsin (1 / (r - 1)) := by
    by_contra hle
    push Not at hle
    have h := sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [arcsin_nonneg.mpr ht0, pi_pos]) (by linarith [pi_pos]) hle
    rw [sin_arcsin (by linarith) ht1, div_le_iff₀ hb0] at h
    linarith
  classical
  have hW := wall_count hb1 c (Finset.univ.filter fun i => ‖c i‖ = r - 1)
    (fun i hi => (Finset.mem_filter.mp hi).2) h2
  have hWcard : (Finset.univ.filter fun i => ‖c i‖ = r - 1).card ≤ 6 := by
    by_contra hgt
    push Not at hgt
    have h7 : (7 : ℝ) ≤ (Finset.univ.filter fun i => ‖c i‖ = r - 1).card := by exact_mod_cast hgt
    have hA0 : 0 ≤ arcsin (1 / (r - 1)) := arcsin_nonneg.mpr ht0
    have := mul_le_mul_of_nonneg_right h7 hA0
    linarith [pi_pos]
  have hcompl : 1 < (Finset.univ.filter fun i => ‖c i‖ = r - 1)ᶜ.card := by
    rw [Finset.card_compl, Fintype.card_fin]; omega
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hcompl
  have hsmall : ∀ i ∈ (Finset.univ.filter fun i => ‖c i‖ = r - 1)ᶜ, ‖c i‖ < 1 := by
    intro i hi
    have hne : ‖c i‖ ≠ r - 1 := fun he =>
      (Finset.mem_compl.mp hi) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)
    rcases h3 i with h | h | h
    · exact absurd h hne
    · rw [h, norm_zero]; norm_num
    · nlinarith [norm_nonneg (c i), mul_pos hb0 (sub_pos.mpr hb52)]
  have := dist_le_norm_add_norm (c i) (c j)
  linarith [h2 i j hij, hsmall i hi, hsmall j hj]

/-! ## The matching arrangements: a ring, and a ring with one circle in the middle -/

theorem chord_sq (b u v : ℝ) :
    (b * cos u - b * cos v) ^ 2 + (b * sin u - b * sin v) ^ 2
      = 4 * b ^ 2 * sin ((u - v) / 2) ^ 2 := by
  have h1 : cos u * cos v + sin u * sin v = 1 - 2 * sin ((u - v) / 2) ^ 2 := by
    have h := cos_two_mul ((u - v) / 2)
    rw [cos_sq', show 2 * ((u - v) / 2) = u - v by ring, cos_sub] at h
    linarith
  have hu := sin_sq_add_cos_sq u
  have hv := sin_sq_add_cos_sq v
  linear_combination b ^ 2 * hu + b ^ 2 * hv - 2 * b ^ 2 * h1

theorem sin_ge_of_mem {t x : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ π / 2) (h1 : t ≤ x) (h2 : x ≤ π - t) :
    sin t ≤ sin x := by
  by_cases hx : x ≤ π / 2
  · exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) hx h1
  · push Not at hx
    rw [← sin_pi_sub x]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)

/-- Points `a` and `c` of `m` equally spaced points on a circle of radius `b ≥ 1 / sin (π/m)` are
at least `2` apart. -/
theorem ring_points {m : ℕ} (hm : 2 ≤ m) {b : ℝ} (hb : 1 ≤ b * sin (π / m)) (hb0 : 0 ≤ b)
    (a c : ℕ) (ha : a < m) (hc : c < m) (hac : a ≠ c) :
    4 ≤ (b * cos (2 * π * (a : ℝ) / m) - b * cos (2 * π * (c : ℝ) / m)) ^ 2
      + (b * sin (2 * π * (a : ℝ) / m) - b * sin (2 * π * (c : ℝ) / m)) ^ 2 := by
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have ht : π / m ≤ π / 2 := div_le_div_of_nonneg_left pi_pos.le (by norm_num) hmR
  have ht0 : 0 ≤ π / m := by positivity
  have core : ∀ a c : ℕ, c < a → a < m →
      4 ≤ 4 * b ^ 2 * sin ((2 * π * (a : ℝ) / m - 2 * π * (c : ℝ) / m) / 2) ^ 2 := by
    intro a c hca ham
    have e : (2 * π * (a : ℝ) / m - 2 * π * (c : ℝ) / m) / 2 = π / m * ((a : ℝ) - c) := by
      field_simp
    rw [e]
    have hd1 : (1 : ℝ) ≤ (a : ℝ) - c := by
      have : (c : ℝ) + 1 ≤ a := by exact_mod_cast hca
      linarith
    have hd2 : (a : ℝ) - c ≤ m - 1 := by
      have h : (a : ℝ) + 1 ≤ m := by exact_mod_cast ham
      have h' : (0 : ℝ) ≤ c := by positivity
      linarith
    have hx1 : π / m ≤ π / m * ((a : ℝ) - c) := by nlinarith
    have hx2 : π / m * ((a : ℝ) - c) ≤ π - π / m := by
      have e2 : π - π / m = π / m * ((m : ℝ) - 1) := by field_simp
      rw [e2]; exact mul_le_mul_of_nonneg_left hd2 ht0
    have hs := sin_ge_of_mem ht0 ht hx1 hx2
    have h1 : 1 ≤ b * sin (π / m * ((a : ℝ) - c)) :=
      le_trans hb (mul_le_mul_of_nonneg_left hs hb0)
    nlinarith
  rw [chord_sq]
  rcases lt_or_gt_of_ne hac with h | h
  · have h' := core c a h hc
    have e : sin ((2 * π * (a : ℝ) / m - 2 * π * (c : ℝ) / m) / 2) ^ 2
        = sin ((2 * π * (c : ℝ) / m - 2 * π * (a : ℝ) / m) / 2) ^ 2 := by
      rw [show (2 * π * (a : ℝ) / m - 2 * π * (c : ℝ) / m) / 2
        = -((2 * π * (c : ℝ) / m - 2 * π * (a : ℝ) / m) / 2) by ring, sin_neg, neg_sq]
    rw [e]; exact h'
  · exact core a c h ha

theorem sin_pi_div_pos {m : ℕ} (hm : 2 ≤ m) : 0 < sin (π / m) := by
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have ht : π / m ≤ π / 2 := div_le_div_of_nonneg_left pi_pos.le (by norm_num) hmR
  exact sin_pos_of_pos_of_lt_pi (div_pos pi_pos (by linarith)) (by linarith [pi_pos])

/-- A ring of `m ≥ 2` circles fits in radius `1 + 1 / sin (π/m)`. -/
theorem ring_packable {m : ℕ} (hm : 2 ≤ m) : Packable (1 + 1 / sin (π / m)) m := by
  have hs0 := sin_pi_div_pos hm
  have hb0 : 0 ≤ 1 / sin (π / m) := by positivity
  have hb : 1 ≤ 1 / sin (π / m) * sin (π / m) := by rw [one_div, inv_mul_cancel₀ hs0.ne']
  have key : Packable (1 / sin (π / m) + 1) m := by
    apply packable_of_coords (fun i : Fin m => 1 / sin (π / m) * cos (2 * π * ((i : ℕ) : ℝ) / m))
      (fun i : Fin m => 1 / sin (π / m) * sin (2 * π * ((i : ℕ) : ℝ) / m)) _ hb0
    · intro i
      have h := cos_sq_add_sin_sq (2 * π * ((i : ℕ) : ℝ) / m)
      have e : (1 / sin (π / m) * cos (2 * π * ((i : ℕ) : ℝ) / m)) ^ 2
          + (1 / sin (π / m) * sin (2 * π * ((i : ℕ) : ℝ) / m)) ^ 2 = (1 / sin (π / m)) ^ 2 := by
        linear_combination (1 / sin (π / m)) ^ 2 * h
      exact e.le
    · intro i j hij
      exact ring_points hm hb hb0 i j i.isLt j.isLt (Fin.val_ne_of_ne hij)
  rw [add_comm]; exact key

/-- A ring of `m ≥ 6` circles with one more in the middle fits in radius `1 + 1 / sin (π/m)`. -/
theorem ring_centre_packable {m : ℕ} (hm : 6 ≤ m) : Packable (1 + 1 / sin (π / m)) (m + 1) := by
  have hm2 : 2 ≤ m := by omega
  have hs0 := sin_pi_div_pos hm2
  have hb0 : 0 ≤ 1 / sin (π / m) := by positivity
  have hb : 1 ≤ 1 / sin (π / m) * sin (π / m) := by rw [one_div, inv_mul_cancel₀ hs0.ne']
  have hb2 : 2 ≤ 1 / sin (π / m) := by
    have hmR : (6 : ℝ) ≤ m := by exact_mod_cast hm
    have hx : π / m ≤ π / 6 := div_le_div_of_nonneg_left pi_pos.le (by norm_num) hmR
    have h := sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [div_pos pi_pos (show (0 : ℝ) < m by linarith), pi_pos]) (by linarith [pi_pos]) hx
    rw [sin_pi_div_six] at h
    rw [le_div_iff₀ hs0]; linarith
  have key : Packable (1 / sin (π / m) + 1) (m + 1) := by
    apply packable_of_coords
      (fun i : Fin (m + 1) =>
        if (i : ℕ) < m then 1 / sin (π / m) * cos (2 * π * ((i : ℕ) : ℝ) / m) else 0)
      (fun i : Fin (m + 1) =>
        if (i : ℕ) < m then 1 / sin (π / m) * sin (2 * π * ((i : ℕ) : ℝ) / m) else 0) _ hb0
    · intro i
      have h := cos_sq_add_sin_sq (2 * π * ((i : ℕ) : ℝ) / m)
      by_cases h1 : (i : ℕ) < m
      · simp only [if_pos h1]
        have e : (1 / sin (π / m) * cos (2 * π * ((i : ℕ) : ℝ) / m)) ^ 2
            + (1 / sin (π / m) * sin (2 * π * ((i : ℕ) : ℝ) / m)) ^ 2 = (1 / sin (π / m)) ^ 2 := by
          linear_combination (1 / sin (π / m)) ^ 2 * h
        exact e.le
      · simp only [if_neg h1]
        nlinarith
    · intro i j hij
      have hne : (i : ℕ) ≠ j := Fin.val_ne_of_ne hij
      have hi := cos_sq_add_sin_sq (2 * π * ((i : ℕ) : ℝ) / m)
      have hj := cos_sq_add_sin_sq (2 * π * ((j : ℕ) : ℝ) / m)
      by_cases h1 : (i : ℕ) < m
      · by_cases h2 : (j : ℕ) < m
        · simp only [if_pos h1, if_pos h2]
          exact ring_points hm2 hb hb0 i j h1 h2 hne
        · simp only [if_pos h1, if_neg h2]
          have e : (1 / sin (π / m) * cos (2 * π * ((i : ℕ) : ℝ) / m) - 0) ^ 2
              + (1 / sin (π / m) * sin (2 * π * ((i : ℕ) : ℝ) / m) - 0) ^ 2
              = (1 / sin (π / m)) ^ 2 := by
            linear_combination (1 / sin (π / m)) ^ 2 * hi
          rw [e]; nlinarith
      · by_cases h2 : (j : ℕ) < m
        · simp only [if_neg h1, if_pos h2]
          have e : (0 - 1 / sin (π / m) * cos (2 * π * ((j : ℕ) : ℝ) / m)) ^ 2
              + (0 - 1 / sin (π / m) * sin (2 * π * ((j : ℕ) : ℝ) / m)) ^ 2
              = (1 / sin (π / m)) ^ 2 := by
            linear_combination (1 / sin (π / m)) ^ 2 * hj
          rw [e]; nlinarith
        · exfalso
          have := i.isLt
          have := j.isLt
          omega
  rw [add_comm]; exact key

/-! ## The best radius for 2 to 8 circles -/

/-- For `2 ≤ n ≤ 6`: `n` unit circles fit in radius `r` exactly when `r ≥ 1 + 1 / sin (π/n)`. -/
theorem packable_iff_ring {r : ℝ} {n : ℕ} (hn : 2 ≤ n) (hn6 : n ≤ 6) :
    Packable r n ↔ 1 + 1 / sin (π / n) ≤ r :=
  ⟨ring_lower_bound hn hn6, fun h => (ring_packable hn).mono h⟩

/-- Seven unit circles fit in radius `r` exactly when `r ≥ 3`. -/
theorem packable_seven_iff {r : ℝ} : Packable r 7 ↔ 3 ≤ r := by
  refine ⟨seven_lower_bound, fun h => ?_⟩
  have h6 := ring_centre_packable (m := 6) le_rfl
  have e : (1 : ℝ) + 1 / sin (π / ((6 : ℕ) : ℝ)) = 3 := by
    push_cast
    rw [sin_pi_div_six]; norm_num
  rw [e] at h6
  exact h6.mono h

/-- Eight unit circles fit in radius `r` exactly when `r ≥ 1 + 1 / sin (π/7)`. -/
theorem packable_eight_iff {r : ℝ} : Packable r 8 ↔ 1 + 1 / sin (π / 7) ≤ r := by
  refine ⟨eight_lower_bound, fun h => ?_⟩
  have h7 := ring_centre_packable (m := 7) (by norm_num)
  have e : (1 : ℝ) + 1 / sin (π / ((7 : ℕ) : ℝ)) = 1 + 1 / sin (π / 7) := by norm_num
  rw [e] at h7
  exact h7.mono h

/-! ## The angle budget, and nine circles -/

/-- Weighted version of `spread_of_sep`: if directions `i` and `j` are at least `w i + w j` apart,
the first and last of them are at least `2 Σ w - w i - w j` apart. -/
theorem spread_weighted {ι : Type*} [DecidableEq ι] (a w : ι → ℝ) :
    ∀ (n : ℕ) (s : Finset ι), s.card = n + 1 →
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → w i + w j ≤ |a i - a j|) →
      ∃ i ∈ s, ∃ j ∈ s, 2 * ∑ l ∈ s, w l - w i - w j ≤ a j - a i := by
  intro n
  induction n with
  | zero =>
    intro s hs _
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hs
    refine ⟨i, Finset.mem_singleton_self i, i, Finset.mem_singleton_self i, ?_⟩
    rw [Finset.sum_singleton]; linarith
  | succ n ih =>
    intro s hs hsep
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨t, ht, hmax⟩ := Finset.exists_max_image s a hne
    have hcard : (s.erase t).card = n + 1 := by
      rw [Finset.card_erase_of_mem ht]; omega
    obtain ⟨i, hi, j, hj, hij⟩ := ih (s.erase t) hcard
      (fun i hi j hj h => hsep i (Finset.mem_of_mem_erase hi) j (Finset.mem_of_mem_erase hj) h)
    refine ⟨i, Finset.mem_of_mem_erase hi, t, ht, ?_⟩
    have hjt : j ≠ t := Finset.ne_of_mem_erase hj
    have h1 := hsep t ht j (Finset.mem_of_mem_erase hj) (Ne.symm hjt)
    have h2 := hmax j (Finset.mem_of_mem_erase hj)
    rw [abs_of_nonneg (by linarith)] at h1
    have h3 := Finset.add_sum_erase s w ht
    linarith

/-- The angle budget. Give each direction `a i` an arc of half-width `w i`. If the arcs do not
overlap, measured either way round the circle, their half-widths add up to at most `π`. -/
theorem angle_budget {ι : Type*} [DecidableEq ι] (a w : ι → ℝ) (s : Finset ι)
    (hw : ∀ i ∈ s, w i ≤ π)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      w i + w j ≤ |a i - a j| ∧ |a i - a j| ≤ 2 * π - (w i + w j)) :
    ∑ l ∈ s, w l ≤ π := by
  rcases Nat.eq_zero_or_pos s.card with h0 | hpos
  · rw [Finset.card_eq_zero.mp h0, Finset.sum_empty]; exact pi_pos.le
  obtain ⟨n, hn⟩ : ∃ n, s.card = n + 1 := ⟨s.card - 1, by omega⟩
  obtain ⟨i, hi, j, hj, hij⟩ := spread_weighted a w n s hn
    (fun i hi j hj h => (hsep i hi j hj h).1)
  by_cases hji : j = i
  · subst hji
    have := hw j hj
    simp only [sub_self] at hij
    linarith
  · have h4 := (hsep j hj i hi hji).2
    have h5 := le_abs_self (a j - a i)
    linarith

/-- Two directions in `(-π, π]` whose difference has cosine at most `cos β` are at least `β` apart,
measured either way round. -/
theorem angle_sep_gen {β : ℝ} (hβ : β ≤ π) {a₁ a₂ : ℝ} (h₁ : -π < a₁) (h₁' : a₁ ≤ π)
    (h₂ : -π < a₂) (h₂' : a₂ ≤ π) (hcos : cos (a₁ - a₂) ≤ cos β) :
    β ≤ |a₁ - a₂| ∧ |a₁ - a₂| ≤ 2 * π - β := by
  have hd : cos |a₁ - a₂| ≤ cos β := by rw [cos_abs]; exact hcos
  have hd0 : 0 ≤ |a₁ - a₂| := abs_nonneg _
  have hd2 : |a₁ - a₂| < 2 * π := by rw [abs_lt]; constructor <;> linarith
  constructor
  · by_contra hlt
    push Not at hlt
    have := cos_lt_cos_of_nonneg_of_le_pi hd0 hβ hlt
    linarith
  · by_contra hlt
    push Not at hlt
    have h := cos_lt_cos_of_nonneg_of_le_pi (x := 2 * π - |a₁ - a₂|) (y := β)
      (by linarith) hβ (by linarith)
    rw [cos_two_pi_sub] at h
    linarith

/-- The cosine law for two centres at least `2` apart, seen from the middle. -/
theorem cos_ang_le {p p' : Pt} (hp : 0 < ‖p‖) (hp' : 0 < ‖p'‖) (hd : 2 ≤ dist p p') :
    2 * ‖p‖ * ‖p'‖ * cos (ang p - ang p') ≤ ‖p‖ ^ 2 + ‖p'‖ ^ 2 - 4 := by
  obtain ⟨hx, hy, -, -⟩ := ang_spec hp rfl
  obtain ⟨hx', hy', -, -⟩ := ang_spec hp' rfl
  have h : (2 : ℝ) ^ 2 ≤ dist p p' ^ 2 := pow_le_pow_left₀ (by norm_num) hd 2
  rw [dist_sq_pt, hx, hy, hx', hy'] at h
  rw [cos_sub]
  have e1 := sin_sq_add_cos_sq (ang p)
  have e2 := sin_sq_add_cos_sq (ang p')
  have key : (‖p‖ * cos (ang p) - ‖p'‖ * cos (ang p')) ^ 2
      + (‖p‖ * sin (ang p) - ‖p'‖ * sin (ang p')) ^ 2
      = ‖p‖ ^ 2 + ‖p'‖ ^ 2
        - 2 * ‖p‖ * ‖p'‖ * (cos (ang p) * cos (ang p') + sin (ang p) * sin (ang p')) := by
    linear_combination ‖p‖ ^ 2 * e1 + ‖p'‖ ^ 2 * e2
  linarith

/-- Three centres pairwise at least `2` apart cannot all be closer than `2/√3` to the middle. -/
theorem three_close {p₁ p₂ p₃ : Pt} (h₁ : ‖p₁‖ ^ 2 < 4 / 3) (h₂ : ‖p₂‖ ^ 2 < 4 / 3)
    (h₃ : ‖p₃‖ ^ 2 < 4 / 3) (d₁₂ : 2 ≤ dist p₁ p₂) (d₁₃ : 2 ≤ dist p₁ p₃)
    (d₂₃ : 2 ≤ dist p₂ p₃) : False := by
  have a := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) d₁₂ 2
  have b := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) d₁₃ 2
  have c := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) d₂₃ 2
  rw [dist_sq_pt] at a b c
  rw [norm_sq_pt] at h₁ h₂ h₃
  nlinarith [sq_nonneg (p₁ 0 + p₂ 0 + p₃ 0), sq_nonneg (p₁ 1 + p₂ 1 + p₃ 1)]

theorem sin_pi_div_eight_gt : (0.382 : ℝ) < sin (π / 8) := by
  have h1 := pi_gt_d2
  have h2 := pi_lt_d2
  have hx0 : 0 < π / 8 := by positivity
  have hx1 : π / 8 ≤ 0.39375 := by linarith
  have h3 := sin_gt_sub_cube hx0
  have h4 : (π / 8) ^ 3 ≤ (0.39375 : ℝ) ^ 3 := pow_le_pow_left₀ hx0.le hx1 3
  have h5 : (0.39375 : ℝ) ^ 3 ≤ 0.0611 := by norm_num
  linarith

theorem cos_pi_div_five_ge : (0.8 : ℝ) ≤ cos (π / 5) := by
  have h2 := pi_lt_d2
  have hx0 : 0 ≤ π / 5 := by positivity
  have hx1 : π / 5 ≤ 0.63 := by linarith
  have h3 := one_sub_sq_div_two_le_cos (x := π / 5)
  have h4 : (π / 5) ^ 2 ≤ (0.63 : ℝ) ^ 2 := pow_le_pow_left₀ hx0 hx1 2
  have h5 : (0.63 : ℝ) ^ 2 = 0.3969 := by norm_num
  rw [h5] at h4
  linarith

/-- Nine unit circles need an outer circle of radius at least `1 + 1 / sin (π/8)`. With a smaller
one, at most seven circles fit on the wall; the other two are between `0.9` and `1.1` from the
middle, and each then blocks too much of the wall for seven circles to fit there. -/
theorem nine_lower_bound {r : ℝ} (h : Packable r 9) : 1 + 1 / sin (π / 8) ≤ r := by
  by_contra hlt
  push Not at hlt
  have hs := sin_pi_div_eight_gt
  have hs0 : 0 < sin (π / 8) := by linarith
  have hb1 : 1 ≤ r - 1 := by
    obtain ⟨c, h1, h2⟩ := h
    have hd := h2 0 1 (by decide)
    have := dist_le_norm_add_norm (c 0) (c 1)
    linarith [h1 0, h1 1]
  have hb0 : 0 < r - 1 := by linarith
  have hbs : (r - 1) * sin (π / 8) < 1 := by
    have h : r - 1 < 1 / sin (π / 8) := by linarith
    rwa [lt_div_iff₀ hs0] at h
  have hb262 : r - 1 < 2.62 := by nlinarith
  have h' : Packable ((r - 1) + 1) 9 := by simpa using h
  obtain ⟨c, h1, h2, h3⟩ := h'.normalize hb0
  have ht0 : (0 : ℝ) ≤ 1 / (r - 1) := by positivity
  have ht1 : 1 / (r - 1) ≤ 1 := by rw [div_le_one hb0]; exact hb1
  have hA : π / 8 < arcsin (1 / (r - 1)) := by
    by_contra hle
    push Not at hle
    have h := sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [arcsin_nonneg.mpr ht0, pi_pos]) (by linarith [pi_pos]) hle
    rw [sin_arcsin (by linarith) ht1, div_le_iff₀ hb0] at h
    linarith
  classical
  -- circles off the wall are closer than 1.1 to the middle
  have hsmall : ∀ i, ¬ ‖c i‖ = r - 1 → ‖c i‖ < 1.1 := by
    intro i hne
    rcases h3 i with h | h | h
    · exact absurd h hne
    · rw [h, norm_zero]; norm_num
    · nlinarith [norm_nonneg (c i), mul_pos hb0 (sub_pos.mpr hb262)]
  -- at most seven on the wall
  have hW := wall_count hb1 c (Finset.univ.filter fun i => ‖c i‖ = r - 1)
    (fun i hi => (Finset.mem_filter.mp hi).2) h2
  have hWcard : (Finset.univ.filter fun i => ‖c i‖ = r - 1).card ≤ 7 := by
    by_contra hgt
    push Not at hgt
    have h8 : (8 : ℝ) ≤ (Finset.univ.filter fun i => ‖c i‖ = r - 1).card := by exact_mod_cast hgt
    have hA0 : 0 ≤ arcsin (1 / (r - 1)) := arcsin_nonneg.mpr ht0
    have := mul_le_mul_of_nonneg_right h8 hA0
    linarith [pi_pos]
  have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 9)))
    (fun i => ‖c i‖ = r - 1)
  rw [Finset.card_univ, Fintype.card_fin] at hsplit
  -- at most two off the wall
  have hCcard : (Finset.univ.filter fun i => ¬ ‖c i‖ = r - 1).card ≤ 2 := by
    by_contra hgt
    push Not at hgt
    obtain ⟨i, hi, j, hj, k, hk, hij, hik, hjk⟩ := Finset.two_lt_card.mp hgt
    have hi' := hsmall i (Finset.mem_filter.mp hi).2
    have hj' := hsmall j (Finset.mem_filter.mp hj).2
    have hk' := hsmall k (Finset.mem_filter.mp hk).2
    exact three_close (by nlinarith [norm_nonneg (c i)]) (by nlinarith [norm_nonneg (c j)])
      (by nlinarith [norm_nonneg (c k)]) (h2 i j hij) (h2 i k hik) (h2 j k hjk)
  have hC2 : (Finset.univ.filter fun i => ¬ ‖c i‖ = r - 1).card = 2 := by omega
  have hW7 : (Finset.univ.filter fun i => ‖c i‖ = r - 1).card = 7 := by omega
  -- the two circles off the wall are farther than 0.9 from the middle
  have hbig : ∀ i, ¬ ‖c i‖ = r - 1 → 0.9 < ‖c i‖ := by
    intro i hne
    obtain ⟨x, y, hxy, hset⟩ := Finset.card_eq_two.mp hC2
    have hi : i ∈ ({x, y} : Finset (Fin 9)) := by
      rw [← hset]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
    have hx : ¬ ‖c x‖ = r - 1 := by
      have : x ∈ (Finset.univ.filter fun i => ¬ ‖c i‖ = r - 1) := by rw [hset]; simp
      exact (Finset.mem_filter.mp this).2
    have hy : ¬ ‖c y‖ = r - 1 := by
      have : y ∈ (Finset.univ.filter fun i => ¬ ‖c i‖ = r - 1) := by rw [hset]; simp
      exact (Finset.mem_filter.mp this).2
    obtain ⟨j, hj, hji⟩ : ∃ j, ¬ ‖c j‖ = r - 1 ∧ j ≠ i := by
      rcases Finset.mem_insert.mp hi with hix | hi2
      · exact ⟨y, hy, fun h => hxy (hix.symm.trans h.symm)⟩
      · rw [Finset.mem_singleton] at hi2
        exact ⟨x, hx, fun h => hxy (h.trans hi2)⟩
    have := dist_le_norm_add_norm (c i) (c j)
    linarith [h2 i j (Ne.symm hji), hsmall j hj]
  have hc5 := cos_pi_div_five_ge
  -- a wall circle and an inner circle are at least π/5 apart in direction
  have hwc : ∀ i j, ‖c i‖ = r - 1 → ¬ ‖c j‖ = r - 1 →
      π / 5 ≤ |ang (c i) - ang (c j)| ∧ |ang (c i) - ang (c j)| ≤ 2 * π - π / 5 := by
    intro i j hi hj
    have hρ1 := hbig j hj
    have hρ2 := hsmall j hj
    have hpi : 0 < ‖c i‖ := by rw [hi]; exact hb0
    have hpj : 0 < ‖c j‖ := by linarith
    have hij : i ≠ j := fun h => hj (h ▸ hi)
    obtain ⟨-, -, l1, u1⟩ := ang_spec hpi rfl
    obtain ⟨-, -, l2, u2⟩ := ang_spec hpj rfl
    have hc := cos_ang_le hpi hpj (h2 i j hij)
    rw [hi] at hc
    apply angle_sep_gen (by linarith [pi_pos]) l1 u1 l2 u2
    have hprod : 0 < 2 * (r - 1) * ‖c j‖ := by positivity
    have hpoly : (r - 1) ^ 2 + ‖c j‖ ^ 2 - 4 ≤ 0.8 * (2 * (r - 1) * ‖c j‖) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hb1) (sub_nonneg.mpr hb262.le),
        mul_nonneg (sub_nonneg.mpr hρ1.le) (sub_nonneg.mpr hρ2.le),
        mul_nonneg (sub_nonneg.mpr hb1) (sub_nonneg.mpr hρ1.le),
        mul_nonneg (sub_nonneg.mpr hb1) (sub_nonneg.mpr hρ2.le),
        mul_nonneg (sub_nonneg.mpr hb262.le) (sub_nonneg.mpr hρ1.le),
        mul_nonneg (sub_nonneg.mpr hb262.le) (sub_nonneg.mpr hρ2.le)]
    have hcos : cos (ang (c i) - ang (c j)) ≤ 0.8 := by
      by_contra hgt
      push Not at hgt
      have := mul_lt_mul_of_pos_left hgt hprod
      linarith
    linarith
  have hbud : ∑ l : Fin 9, (if ‖c l‖ = r - 1 then π / 8 else 3 * π / 40) ≤ π := by
    apply angle_budget (fun i => ang (c i))
    · intro i _
      split_ifs <;> linarith [pi_pos]
    · intro i _ j _ hij
      by_cases hi : ‖c i‖ = r - 1
      · by_cases hj : ‖c j‖ = r - 1
        · simp only [if_pos hi, if_pos hj]
          obtain ⟨-, -, l1, u1⟩ := ang_spec hb0 hi
          obtain ⟨-, -, l2, u2⟩ := ang_spec hb0 hj
          have hc := cos_ang_le (by rw [hi]; exact hb0) (by rw [hj]; exact hb0) (h2 i j hij)
          rw [hi, hj] at hc
          have hb2 : 0 < (r - 1) ^ 2 := by positivity
          have hcos : cos (ang (c i) - ang (c j)) ≤ 1 - 2 / (r - 1) ^ 2 := by
            have e3 : 1 - 2 / (r - 1) ^ 2 = ((r - 1) ^ 2 - 2) / (r - 1) ^ 2 := by field_simp
            rw [e3, le_div_iff₀ hb2]
            nlinarith
          have := angle_sep hb1 l1 u1 l2 u2 hcos
          constructor <;> linarith [this.1, this.2]
        · simp only [if_pos hi, if_neg hj]
          have := hwc i j hi hj
          constructor <;> linarith [this.1, this.2, pi_pos]
      · by_cases hj : ‖c j‖ = r - 1
        · simp only [if_neg hi, if_pos hj]
          have := hwc j i hj hi
          rw [abs_sub_comm] at this
          constructor <;> linarith [this.1, this.2, pi_pos]
        · simp only [if_neg hi, if_neg hj]
          have hρi1 := hbig i hi
          have hρi2 := hsmall i hi
          have hρj1 := hbig j hj
          have hρj2 := hsmall j hj
          have hpi : 0 < ‖c i‖ := by linarith
          have hpj : 0 < ‖c j‖ := by linarith
          obtain ⟨-, -, l1, u1⟩ := ang_spec hpi rfl
          obtain ⟨-, -, l2, u2⟩ := ang_spec hpj rfl
          have hc := cos_ang_le hpi hpj (h2 i j hij)
          have hprod : 0 < 2 * ‖c i‖ * ‖c j‖ := by positivity
          have hcos : cos (ang (c i) - ang (c j)) ≤ cos (π / 2) := by
            rw [cos_pi_div_two]
            by_contra hgt
            push Not at hgt
            have := mul_pos hprod hgt
            nlinarith
          have := angle_sep_gen (by linarith [pi_pos]) l1 u1 l2 u2 hcos
          constructor <;> linarith [this.1, this.2, pi_pos]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, hW7, hC2] at hbud
  simp only [nsmul_eq_mul] at hbud
  push_cast at hbud
  linarith [pi_pos]

/-- Nine unit circles fit in radius `r` exactly when `r ≥ 1 + 1 / sin (π/8)`. -/
theorem packable_nine_iff {r : ℝ} : Packable r 9 ↔ 1 + 1 / sin (π / 8) ≤ r := by
  refine ⟨nine_lower_bound, fun h => ?_⟩
  have h8 := ring_centre_packable (m := 8) (by norm_num)
  have e : (1 : ℝ) + 1 / sin (π / ((8 : ℕ) : ℝ)) = 1 + 1 / sin (π / 8) := by norm_num
  rw [e] at h8
  exact h8.mono h

end CirclePacking
