import CirclePacking.Loops

/-!
# Peeling and wrapping: relating a packing to a smaller one, for every number of circles

* `Packable.peel`: take the circles on the wall away from a packing in radius `b + 1`. There are at
  most `π / arcsin (1/b)` of them, and the rest fit in the smaller radius `b - 4/b + 1`.
* `Packable.wrap`: put a ring of `m` circles round a packing. If `k` circles fit in radius `b - 1` and
  a ring of `m` fits on a circle of radius `b`, then `k + m` circles fit in radius `b + 1`.

Together: going in by one layer of circles, the outer radius drops by at least `4/b` and at most `2`.
-/

namespace CirclePacking

open Real

/-- Part of a packing is a packing: the circles in a set `s`, if their centres are within `ρ - 1` of
the middle, fit in radius `ρ`. -/
theorem packable_of_subfamily {n : ℕ} (c : Fin n → Pt)
    (hsep : ∀ i j, i ≠ j → 2 ≤ dist (c i) (c j)) (s : Finset (Fin n)) {ρ : ℝ}
    (hs : ∀ i ∈ s, ‖c i‖ + 1 ≤ ρ) : Packable ρ s.card := by
  refine ⟨fun j => c (s.orderEmbOfFin rfl j), fun j => hs _ (Finset.orderEmbOfFin_mem s rfl j),
    fun j l hjl => ?_⟩
  exact hsep _ _ (fun h => hjl ((s.orderEmbOfFin rfl).injective h))

/-- Peeling. If `n` circles fit in radius `b + 1` with `b ≥ 2`, then `n = m + k` where `m` circles
fit on the wall and `k` circles fit in radius `b - 4/b + 1`. -/
theorem Packable.peel {b : ℝ} {n : ℕ} (hb : 2 ≤ b) (h : Packable (b + 1) n) :
    ∃ m k : ℕ, m + k = n ∧ (m : ℝ) * (2 * arcsin (1 / b)) ≤ 2 * π ∧
      Packable (b - 4 / b + 1) k := by
  have hb0 : 0 < b := by linarith
  obtain ⟨c, h1, h2, h3⟩ := h.normalize hb0
  classical
  refine ⟨(Finset.univ.filter fun i => ‖c i‖ = b).card,
    (Finset.univ.filter fun i => ¬ ‖c i‖ = b).card, ?_, ?_, ?_⟩
  · have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (fun i => ‖c i‖ = b)
    rwa [Finset.card_univ, Fintype.card_fin] at this
  · exact wall_count (by linarith) c _ (fun i hi => (Finset.mem_filter.mp hi).2) h2
  · apply packable_of_subfamily c h2
    intro i hi
    have hne := (Finset.mem_filter.mp hi).2
    have e : b - 4 / b = (b ^ 2 - 4) / b := by field_simp
    have hq : 0 ≤ b - 4 / b := by
      rw [e]; apply div_nonneg _ hb0.le; nlinarith
    rcases h3 i with h | h | h
    · exact absurd h hne
    · rw [h, norm_zero]; linarith
    · have : ‖c i‖ < b - 4 / b := by
        rw [e, lt_div_iff₀ hb0]; linarith [mul_comm b ‖c i‖]
      linarith

theorem inner_ring {x y r b θ : ℝ} (hxy : x ^ 2 + y ^ 2 ≤ r ^ 2) (hr : 0 ≤ r) (hrb : r + 2 ≤ b) :
    4 ≤ (x - b * cos θ) ^ 2 + (y - b * sin θ) ^ 2 := by
  have hc := sin_sq_add_cos_sq θ
  have e : (x * cos θ + y * sin θ) ^ 2 + (x * sin θ - y * cos θ) ^ 2 = x ^ 2 + y ^ 2 := by
    linear_combination (x ^ 2 + y ^ 2) * hc
  have ht2 : (x * cos θ + y * sin θ) ^ 2 ≤ r ^ 2 := by
    nlinarith [sq_nonneg (x * sin θ - y * cos θ)]
  have ht : x * cos θ + y * sin θ ≤ r := by nlinarith
  have e2 : (x - b * cos θ) ^ 2 + (y - b * sin θ) ^ 2
      = x ^ 2 + y ^ 2 + b ^ 2 - 2 * b * (x * cos θ + y * sin θ) := by
    linear_combination b ^ 2 * hc
  rw [e2]
  have h5 : 2 ≤ b - (x * cos θ + y * sin θ) := by linarith
  nlinarith [mul_self_nonneg (b - (x * cos θ + y * sin θ) - 2),
    sq_nonneg (x * sin θ - y * cos θ)]

/-- Wrapping. If `k` circles fit in radius `ρ ≤ b - 1` and `m ≥ 2` circles fit in a ring on a circle
of radius `b` (that is, `b sin (π/m) ≥ 1`), then `k + m` circles fit in radius `b + 1`. -/
theorem Packable.wrap {ρ b : ℝ} {k m : ℕ} (hm : 2 ≤ m) (h : Packable ρ k)
    (hb : 1 ≤ b * sin (π / m)) (hρ : ρ + 1 ≤ b) : Packable (b + 1) (k + m) := by
  have hb0 : 0 ≤ b := by
    by_contra hneg
    push Not at hneg
    nlinarith [sin_pi_div_pos hm]
  obtain ⟨c, h1, h2⟩ := h
  apply packable_of_coords
    (fun i : Fin (k + m) => Fin.addCases (fun i => c i 0)
      (fun j : Fin m => b * cos (2 * π * ((j : ℕ) : ℝ) / m)) i)
    (fun i : Fin (k + m) => Fin.addCases (fun i => c i 1)
      (fun j : Fin m => b * sin (2 * π * ((j : ℕ) : ℝ) / m)) i) b hb0
  · intro i
    induction i using Fin.addCases with
    | left i =>
      simp only [Fin.addCases_left]
      rw [← norm_sq_pt]
      have := h1 i
      have := norm_nonneg (c i)
      nlinarith
    | right j =>
      simp only [Fin.addCases_right]
      have hcs := cos_sq_add_sin_sq (2 * π * ((j : ℕ) : ℝ) / m)
      have e : (b * cos (2 * π * ((j : ℕ) : ℝ) / m)) ^ 2
          + (b * sin (2 * π * ((j : ℕ) : ℝ) / m)) ^ 2 = b ^ 2 := by
        linear_combination b ^ 2 * hcs
      exact e.le
  · intro i j hij
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        simp only [Fin.addCases_left]
        rw [← dist_sq_pt]
        have hne : i ≠ j := fun h => hij (congrArg _ h)
        have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) (h2 i j hne) 2
        linarith
      | right j =>
        simp only [Fin.addCases_left, Fin.addCases_right]
        exact inner_ring (norm_sq_pt (c i)).ge (norm_nonneg _) (by linarith [h1 i])
    | right i =>
      induction j using Fin.addCases with
      | left j =>
        simp only [Fin.addCases_left, Fin.addCases_right]
        have := inner_ring (θ := 2 * π * ((i : ℕ) : ℝ) / m) (norm_sq_pt (c j)).ge (norm_nonneg _)
          (by linarith [h1 j] : ‖c j‖ + 2 ≤ b)
        have e : (b * cos (2 * π * ((i : ℕ) : ℝ) / m) - c j 0) ^ 2
            + (b * sin (2 * π * ((i : ℕ) : ℝ) / m) - c j 1) ^ 2
            = (c j 0 - b * cos (2 * π * ((i : ℕ) : ℝ) / m)) ^ 2
              + (c j 1 - b * sin (2 * π * ((i : ℕ) : ℝ) / m)) ^ 2 := by ring
        rw [e]; exact this
      | right j =>
        simp only [Fin.addCases_right]
        exact ring_points hm hb hb0 i j i.isLt j.isLt (fun h => hij (congrArg _ (Fin.ext h)))

end CirclePacking
