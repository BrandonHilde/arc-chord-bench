import CirclePacking.Unified

/-!
# The full-turn rule as an exact test, for every number of circles

`packable_iff_loops`: `n` unit circles fit in a circle of radius `b + 1` exactly when distances
`ρ 0, …, ρ (n-1)` from the middle can be chosen, each between `0` and `b`, so that every closed loop
through the circles obeys the full-turn rule.

The distances are listed in the order the centres appear going round the middle. A step of a loop from
circle `i` to circle `j` asks for the angle `need (ρ i) (ρ j)` that two circles at those distances must
keep between them; a step that goes backwards in the list has passed the starting direction, so it gets
a full turn `2π` back. The rule says that no loop asks for more than it gets back.

The proof has two parts: a packing is the same as a choice of distances and directions satisfying
difference inequalities (`polar_iff`), and difference inequalities `c u v ≤ x v - x u` can be solved
exactly when no loop has positive total (`exists_potential`).
-/

namespace CirclePacking

open Real

/-! ## Difference inequalities and loops -/

/-- Total of `c` along the walk from `u` through the listed vertices to `e`. -/
def walkSum {ι : Type*} (c : ι → ι → ℝ) : ι → List ι → ι → ℝ
  | u, [], e => c u e
  | u, v :: L, e => c u v + walkSum c v L e

@[simp] theorem walkSum_nil {ι : Type*} (c : ι → ι → ℝ) (u e : ι) : walkSum c u [] e = c u e := rfl

@[simp] theorem walkSum_cons {ι : Type*} (c : ι → ι → ℝ) (u v e : ι) (L : List ι) :
    walkSum c u (v :: L) e = c u v + walkSum c v L e := rfl

/-- If `c u v ≤ x v - x u` for all `u`, `v`, every walk from `u` to `e` totals at most `x e - x u`. -/
theorem walkSum_le {ι : Type*} {c : ι → ι → ℝ} {x : ι → ℝ} (h : ∀ u v, c u v ≤ x v - x u) :
    ∀ (L : List ι) (u e : ι), walkSum c u L e ≤ x e - x u := by
  intro L
  induction L with
  | nil => intro u e; simpa using h u e
  | cons v L ih =>
    intro u e
    have h1 := h u v
    have h2 := ih v e
    simp only [walkSum_cons]
    linarith

/-- Removing the last variable: the strongest inequality between `u` and `v` that follows either
directly or by going through the last variable. -/
def elimLast {n : ℕ} (c : Fin (n + 1) → Fin (n + 1) → ℝ) : Fin n → Fin n → ℝ :=
  fun u v => max (c u.castSucc v.castSucc) (c u.castSucc (Fin.last n) + c (Fin.last n) v.castSucc)

theorem elimLast_lift {n : ℕ} (c : Fin (n + 1) → Fin (n + 1) → ℝ) :
    ∀ (L : List (Fin n)) (u e : Fin n), ∃ L' : List (Fin (n + 1)),
      walkSum (elimLast c) u L e ≤ walkSum c u.castSucc L' e.castSucc := by
  intro L
  induction L with
  | nil =>
    intro u e
    rcases le_total (c u.castSucc (Fin.last n) + c (Fin.last n) e.castSucc)
      (c u.castSucc e.castSucc) with h | h
    · exact ⟨[], by simp [elimLast, max_eq_left h]⟩
    · exact ⟨[Fin.last n], by simp [elimLast, max_eq_right h]⟩
  | cons v L ih =>
    intro u e
    obtain ⟨L'', hL''⟩ := ih v e
    rcases le_total (c u.castSucc (Fin.last n) + c (Fin.last n) v.castSucc)
      (c u.castSucc v.castSucc) with h | h
    · refine ⟨v.castSucc :: L'', ?_⟩
      simp only [walkSum_cons, elimLast, max_eq_left h]
      linarith
    · refine ⟨Fin.last n :: v.castSucc :: L'', ?_⟩
      simp only [walkSum_cons, elimLast, max_eq_right h]
      linarith

theorem exists_between_fin {n : ℕ} (lo up : Fin n → ℝ) (h : ∀ u v, lo u ≤ up v) :
    ∃ z, (∀ u, lo u ≤ z) ∧ ∀ v, z ≤ up v := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, fun u => u.elim0, fun v => v.elim0⟩
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact ⟨Finset.univ.sup' Finset.univ_nonempty lo,
      fun u => Finset.le_sup' lo (Finset.mem_univ u),
      fun v => Finset.sup'_le _ _ (fun u _ => h u v)⟩

/-- Difference inequalities `c u v ≤ x v - x u` have a solution as soon as no closed loop has a
positive total. -/
theorem exists_potential : ∀ (n : ℕ) (c : Fin n → Fin n → ℝ),
    (∀ v L, walkSum c v L v ≤ 0) → ∃ x : Fin n → ℝ, ∀ u v, c u v ≤ x v - x u := by
  intro n
  induction n with
  | zero => intro c _; exact ⟨fun i => i.elim0, fun u => u.elim0⟩
  | succ n ih =>
    intro c hc
    have hc' : ∀ v L, walkSum (elimLast c) v L v ≤ 0 := by
      intro v L
      obtain ⟨L', h⟩ := elimLast_lift c L v v
      exact h.trans (hc _ L')
    obtain ⟨x', hx'⟩ := ih (elimLast c) hc'
    obtain ⟨z, hz1, hz2⟩ := exists_between_fin (fun u => x' u + c u.castSucc (Fin.last n))
      (fun v => x' v - c (Fin.last n) v.castSucc) (by
        intro u v
        have h1 := hx' u v
        have h2 := le_max_right (c u.castSucc v.castSucc)
          (c u.castSucc (Fin.last n) + c (Fin.last n) v.castSucc)
        simp only [elimLast] at h1
        linarith)
    refine ⟨Fin.lastCases z x', fun u v => ?_⟩
    rcases Fin.eq_castSucc_or_eq_last u with ⟨u', rfl⟩ | rfl
    · rcases Fin.eq_castSucc_or_eq_last v with ⟨v', rfl⟩ | rfl
      · simp only [Fin.lastCases_castSucc]
        have h1 := hx' u' v'
        have h2 := le_max_left (c u'.castSucc v'.castSucc)
          (c u'.castSucc (Fin.last n) + c (Fin.last n) v'.castSucc)
        simp only [elimLast] at h1
        linarith
      · simp only [Fin.lastCases_castSucc, Fin.lastCases_last]
        have := hz1 u'
        linarith
    · rcases Fin.eq_castSucc_or_eq_last v with ⟨v', rfl⟩ | rfl
      · simp only [Fin.lastCases_castSucc, Fin.lastCases_last]
        have := hz2 v'
        linarith
      · simp only [Fin.lastCases_last]
        have := hc (Fin.last n) []
        simp only [walkSum_nil] at this
        linarith

/-! ## The angle two circles need between them -/

/-- The angle, seen from the middle, that two unit circles with centres at distances `r` and `s` from
the middle must keep between them. If `r + s < 2` they cannot both be there at all, and the value `4`
(more than half a turn) records that. If `|r - s| ≥ 2` they never meet. -/
noncomputable def need (r s : ℝ) : ℝ :=
  if r + s < 2 then 4 else if 2 ≤ |r - s| then 0 else arccos ((r ^ 2 + s ^ 2 - 4) / (2 * r * s))

theorem need_comm (r s : ℝ) : need r s = need s r := by
  have e : (r ^ 2 + s ^ 2 - 4) / (2 * r * s) = (s ^ 2 + r ^ 2 - 4) / (2 * s * r) := by ring
  simp only [need, add_comm r s, abs_sub_comm r s, e]

theorem need_nonneg (r s : ℝ) : 0 ≤ need r s := by
  unfold need
  split_ifs
  · norm_num
  · exact le_rfl
  · exact arccos_nonneg _

theorem cos_le_cos_iff_mem {β Δ : ℝ} (hβ0 : 0 ≤ β) (hβ : β ≤ π) (h0 : 0 ≤ Δ) (h2 : Δ ≤ 2 * π) :
    cos Δ ≤ cos β ↔ β ≤ Δ ∧ Δ ≤ 2 * π - β := by
  constructor
  · intro h
    constructor
    · by_contra hlt
      push Not at hlt
      have := cos_lt_cos_of_nonneg_of_le_pi h0 hβ hlt
      linarith
    · by_contra hlt
      push Not at hlt
      have h' := cos_lt_cos_of_nonneg_of_le_pi (x := 2 * π - Δ) (y := β)
        (by linarith) hβ (by linarith)
      rw [cos_two_pi_sub] at h'
      linarith
  · rintro ⟨h3, h4⟩
    by_cases hΔ : Δ ≤ π
    · exact cos_le_cos_of_nonneg_of_le_pi hβ0 hΔ h3
    · push Not at hΔ
      have h' := cos_le_cos_of_nonneg_of_le_pi hβ0 (y := 2 * π - Δ) (by linarith) (by linarith)
      rwa [cos_two_pi_sub] at h'

/-- Two centres at distances `r`, `s` from the middle, with directions `Δ` apart, are at least `2`
apart exactly when `Δ` is at least `need r s` measured either way round. -/
theorem polar_iff {r s Δ : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (h0 : 0 ≤ Δ) (h2 : Δ ≤ 2 * π) :
    4 ≤ r ^ 2 + s ^ 2 - 2 * r * s * cos Δ ↔ need r s ≤ Δ ∧ Δ ≤ 2 * π - need r s := by
  have hrs : 0 ≤ r * s := mul_nonneg hr hs
  unfold need
  split_ifs with h1 h3
  · constructor
    · intro h
      exfalso
      nlinarith [neg_one_le_cos Δ]
    · rintro ⟨h4, h5⟩
      exfalso
      linarith [pi_lt_four]
  · constructor
    · intro _
      exact ⟨h0, by linarith⟩
    · intro _
      have h4 : 4 ≤ |r - s| ^ 2 := by nlinarith [abs_nonneg (r - s)]
      rw [sq_abs] at h4
      nlinarith [cos_le_one Δ]
  · push Not at h1 h3
    obtain ⟨h3a, h3b⟩ := abs_lt.mp h3
    have hr' : 0 < r := by linarith
    have hs' : 0 < s := by linarith
    have hpos : 0 < 2 * r * s := by positivity
    have hk1 : (r ^ 2 + s ^ 2 - 4) / (2 * r * s) ≤ 1 := by
      rw [div_le_one hpos]; nlinarith
    have hk2 : -1 ≤ (r ^ 2 + s ^ 2 - 4) / (2 * r * s) := by
      rw [le_div_iff₀ hpos]; nlinarith
    have hcos : 4 ≤ r ^ 2 + s ^ 2 - 2 * r * s * cos Δ
        ↔ cos Δ ≤ cos (arccos ((r ^ 2 + s ^ 2 - 4) / (2 * r * s))) := by
      rw [cos_arccos hk2 hk1, le_div_iff₀ hpos]
      constructor <;> intro h <;> linarith
    rw [hcos]
    exact cos_le_cos_iff_mem (arccos_nonneg _) (arccos_le_pi _) h0 h2

/-! ## The exact test -/

/-- What a step of a loop from circle `i` to circle `j` asks for: the angle the two circles need, less
a full turn if the step goes backwards in the list. -/
noncomputable def demand {n : ℕ} (ρ : Fin n → ℝ) (i j : Fin n) : ℝ :=
  if i = j then 0 else if i < j then need (ρ i) (ρ j) else need (ρ i) (ρ j) - 2 * π

theorem dist_sq_polar (ρ ρ' a a' : ℝ) :
    (ρ * cos a - ρ' * cos a') ^ 2 + (ρ * sin a - ρ' * sin a') ^ 2
      = ρ ^ 2 + ρ' ^ 2 - 2 * ρ * ρ' * cos (a - a') := by
  rw [cos_sub]
  linear_combination ρ ^ 2 * sin_sq_add_cos_sq a + ρ' ^ 2 * sin_sq_add_cos_sq a'

theorem ang_spec0 (p : Pt) :
    p 0 = ‖p‖ * cos (ang p) ∧ p 1 = ‖p‖ * sin (ang p) ∧ -π < ang p ∧ ang p ≤ π := by
  by_cases h : ‖p‖ = 0
  · have hp : p = 0 := norm_eq_zero.mp h
    subst hp
    exact ⟨by simp, by simp, Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
  · exact ang_spec (lt_of_le_of_ne (norm_nonneg p) (Ne.symm h)) rfl

/-- **The full-turn rule as an exact test.** `n` unit circles fit in a circle of radius `b + 1`
exactly when distances from the middle can be chosen, each between `0` and `b` and listed in the order
the centres go round the middle, so that no closed loop asks for more turning than it gets back. -/
theorem packable_iff_loops {b : ℝ} {n : ℕ} :
    Packable (b + 1) n ↔ ∃ ρ : Fin n → ℝ, (∀ i, 0 ≤ ρ i ∧ ρ i ≤ b) ∧
      ∀ (v : Fin n) (L : List (Fin n)), walkSum (demand ρ) v L v ≤ 0 := by
  constructor
  · rintro ⟨c, h1, h2⟩
    have hmono : Monotone ((fun i => ang (c i)) ∘ Tuple.sort fun i => ang (c i)) :=
      Tuple.monotone_sort _
    set σ := Tuple.sort fun i => ang (c i) with hσ
    refine ⟨fun i => ‖c (σ i)‖, fun i => ⟨norm_nonneg _, by linarith [h1 (σ i)]⟩, ?_⟩
    have pair : ∀ u v : Fin n, u < v →
        need ‖c (σ u)‖ ‖c (σ v)‖ ≤ ang (c (σ v)) - ang (c (σ u)) ∧
          ang (c (σ v)) - ang (c (σ u)) ≤ 2 * π - need ‖c (σ u)‖ ‖c (σ v)‖ := by
      intro u v huv
      obtain ⟨hx, hy, l1, u1⟩ := ang_spec0 (c (σ u))
      obtain ⟨hx', hy', l2, u2⟩ := ang_spec0 (c (σ v))
      have hΔ0 : 0 ≤ ang (c (σ v)) - ang (c (σ u)) := sub_nonneg.mpr (hmono huv.le)
      have hΔ2 : ang (c (σ v)) - ang (c (σ u)) ≤ 2 * π := by linarith
      have hd := h2 (σ u) (σ v) (σ.injective.ne huv.ne)
      have hsq : (2 : ℝ) ^ 2 ≤ dist (c (σ u)) (c (σ v)) ^ 2 :=
        pow_le_pow_left₀ (by norm_num) hd 2
      rw [dist_sq_pt, hx, hy, hx', hy', dist_sq_polar,
        show ang (c (σ u)) - ang (c (σ v)) = -(ang (c (σ v)) - ang (c (σ u))) by ring, cos_neg] at hsq
      exact (polar_iff (norm_nonneg _) (norm_nonneg _) hΔ0 hΔ2).mp (by linarith)
    have key : ∀ u v : Fin n, demand (fun i => ‖c (σ i)‖) u v
        ≤ ang (c (σ v)) - ang (c (σ u)) := by
      intro u v
      unfold demand
      split_ifs with huv hlt
      · subst huv; simp
      · exact (pair u v hlt).1
      · have hvu : v < u := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm huv)
        have := (pair v u hvu).2
        rw [need_comm]
        linarith
    intro v L
    have := walkSum_le (x := fun i => ang (c (σ i))) key L v v
    simpa using this
  · rintro ⟨ρ, hρ, hloop⟩
    obtain ⟨x, hx⟩ := exists_potential n (demand ρ) hloop
    rcases n with _ | m
    · exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
    have hb : 0 ≤ b := le_trans (hρ 0).1 (hρ 0).2
    apply packable_of_coords (fun i => ρ i * cos (x i)) (fun i => ρ i * sin (x i)) b hb
    · intro i
      have e : (ρ i * cos (x i)) ^ 2 + (ρ i * sin (x i)) ^ 2 = ρ i ^ 2 := by
        linear_combination ρ i ^ 2 * cos_sq_add_sin_sq (x i)
      rw [e]
      exact pow_le_pow_left₀ (hρ i).1 (hρ i).2 2
    · intro i j hij
      rw [dist_sq_polar]
      rcases lt_or_gt_of_ne hij with h | h
      · have h1 := hx i j
        have h2 := hx j i
        simp only [demand, if_neg hij, if_pos h] at h1
        simp only [demand, if_neg (Ne.symm hij), if_neg (not_lt.mpr h.le)] at h2
        rw [need_comm] at h2
        have hn := need_nonneg (ρ i) (ρ j)
        have := (polar_iff (hρ i).1 (hρ j).1 (by linarith) (by linarith)).mpr ⟨h1, by linarith⟩
        rw [show x i - x j = -(x j - x i) by ring, cos_neg]
        exact this
      · have h1 := hx j i
        have h2 := hx i j
        simp only [demand, if_neg (Ne.symm hij), if_pos h] at h1
        simp only [demand, if_neg hij, if_neg (not_lt.mpr h.le)] at h2
        rw [need_comm] at h2
        have hn := need_nonneg (ρ j) (ρ i)
        have := (polar_iff (hρ j).1 (hρ i).1 (by linarith) (by linarith)).mpr ⟨h1, by linarith⟩
        linarith

end CirclePacking
