import Mathlib

/-!
# Curves, their lengths, and pushing a curve onto a convex body

`Within A p q L` says that `p` and `q` can be joined by a continuous curve that stays in `A`
and has length at most `L`.
-/

set_option linter.unusedSectionVars false

open Set
open scoped ENNReal NNReal

namespace Roundness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `p` and `q` can be joined inside `A` by a continuous curve of length at most `L`. -/
def Within (A : Set E) (p q : E) (L : ℝ) : Prop :=
  ∃ c : ℝ → E, ContinuousOn c (Icc 0 1) ∧ c 0 = p ∧ c 1 = q ∧ (∀ t ∈ Icc (0 : ℝ) 1, c t ∈ A) ∧
    eVariationOn c (Icc 0 1) ≤ ENNReal.ofReal L

theorem Within.mono {A : Set E} {p q : E} {L M : ℝ} (h : Within A p q L) (hLM : L ≤ M) :
    Within A p q M := by
  obtain ⟨c, h1, h2, h3, h4, h5⟩ := h
  exact ⟨c, h1, h2, h3, h4, h5.trans (ENNReal.ofReal_le_ofReal hLM)⟩

theorem Within.symm {A : Set E} {p q : E} {L : ℝ} (h : Within A p q L) : Within A q p L := by
  obtain ⟨c, h1, h2, h3, h4, h5⟩ := h
  have hm : MapsTo (fun t : ℝ => 1 - t) (Icc 0 1) (Icc 0 1) := by
    intro t ht
    simp only [mem_Icc] at ht ⊢
    constructor <;> linarith [ht.1, ht.2]
  refine ⟨c ∘ fun t => 1 - t, h1.comp (by fun_prop) hm, by simp [h3], by simp [h2],
    fun t ht => h4 _ (hm ht), le_trans ?_ h5⟩
  exact eVariationOn.comp_le_of_antitoneOn c _ (fun a _ b _ hab => sub_le_sub_left hab 1) hm

theorem Within.trans {A : Set E} {p q r : E} {L M : ℝ} (h : Within A p q L)
    (h' : Within A q r M) (hL : 0 ≤ L) (hM : 0 ≤ M) : Within A p r (L + M) := by
  obtain ⟨c, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨d, k1, k2, k3, k4, k5⟩ := h'
  have m1 : MapsTo (fun t : ℝ => 2 * t) (Icc 0 (1 / 2)) (Icc 0 1) := by
    intro t ht
    simp only [mem_Icc] at ht ⊢
    constructor <;> linarith [ht.1, ht.2]
  have m2 : MapsTo (fun t : ℝ => 2 * t - 1) (Icc (1 / 2) 1) (Icc 0 1) := by
    intro t ht
    simp only [mem_Icc] at ht ⊢
    constructor <;> linarith [ht.1, ht.2]
  let e : ℝ → E := fun t => if t ≤ 1 / 2 then c (2 * t) else d (2 * t - 1)
  have e1 : EqOn e (c ∘ fun t => 2 * t) (Icc 0 (1 / 2)) := by
    intro t ht
    simp only [e, Function.comp, if_pos ht.2]
  have e2 : EqOn e (d ∘ fun t => 2 * t - 1) (Icc (1 / 2) 1) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with h | h
    · subst h
      norm_num [e, h3, k2]
    · simp only [e, Function.comp, if_neg (not_le.mpr h)]
  have hu : Icc (0 : ℝ) (1 / 2) ∪ Icc (1 / 2) 1 = Icc 0 1 :=
    Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)
  refine ⟨e, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hu]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
    · exact (h1.comp (by fun_prop) m1).congr e1
    · exact (k1.comp (by fun_prop) m2).congr e2
  · rw [e1 (by norm_num)]
    simp [h2]
  · rw [e2 (by norm_num)]
    norm_num [k3]
  · intro t ht
    rcases le_total t (1 / 2) with h | h
    · rw [e1 ⟨ht.1, h⟩]
      exact h4 _ (m1 ⟨ht.1, h⟩)
    · rw [e2 ⟨h, ht.2⟩]
      exact k4 _ (m2 ⟨h, ht.2⟩)
  · have hs := eVariationOn.Icc_add_Icc e (s := univ) (a := (0 : ℝ)) (b := 1 / 2) (c := 1)
      (by norm_num) (by norm_num) (mem_univ _)
    simp only [univ_inter] at hs
    rw [← hs, ENNReal.ofReal_add hL hM, eVariationOn.eq_of_eqOn e1, eVariationOn.eq_of_eqOn e2]
    refine add_le_add (le_trans ?_ h5) (le_trans ?_ k5)
    · exact eVariationOn.comp_le_of_monotoneOn c _ (fun a _ b _ hab => by simpa using hab) m1
    · exact eVariationOn.comp_le_of_monotoneOn d _ (fun a _ b _ hab => by simpa using hab) m2

/-- A curve whose increments are controlled by an "energy" `e` has length at most `L`
if the total energy is at most `L ^ 2`. This is the Cauchy-Schwarz inequality. -/
theorem variation_le_of_energy {c : ℝ → E} {e : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (h : ∀ s t, 0 ≤ s → s ≤ t → t ≤ 1 → ‖c t - c s‖ ^ 2 ≤ (t - s) * (e t - e s))
    (he : e 1 - e 0 ≤ L ^ 2) : eVariationOn c (Icc 0 1) ≤ ENNReal.ofReal L := by
  have mono : ∀ s t, 0 ≤ s → s ≤ t → t ≤ 1 → e s ≤ e t := by
    intro s t h0 hst h1
    rcases eq_or_lt_of_le hst with h' | h'
    · rw [h']
    · have := (sq_nonneg _).trans (h s t h0 hst h1)
      have := nonneg_of_mul_nonneg_right this (by linarith)
      linarith
  have step : ∀ s t, 0 ≤ s → s ≤ t → t ≤ 1 →
      ‖c t - c s‖ ≤ (L * (t - s) + (e t - e s) / L) / 2 := by
    intro s t h0 hst h1
    have m := mono s t h0 hst h1
    refine abs_le_of_sq_le_sq' ?_ (by have := div_nonneg (sub_nonneg.2 m) hL.le; nlinarith) |>.2
    have key : (t - s) * (e t - e s) = (L * (t - s)) * ((e t - e s) / L) := by field_simp
    have := h s t h0 hst h1
    rw [key] at this
    nlinarith [sq_nonneg (L * (t - s) - (e t - e s) / L)]
  refine iSup_le ?_
  rintro ⟨n, u, hu, us⟩
  have us' : ∀ i, 0 ≤ u i ∧ u i ≤ 1 := us
  simp only [edist_dist, dist_eq_norm]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  calc ∑ i ∈ Finset.range n, ‖c (u (i + 1)) - c (u i)‖
      ≤ ∑ i ∈ Finset.range n,
          ((L * u (i + 1) + e (u (i + 1)) / L) / 2 - (L * u i + e (u i) / L) / 2) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have := step _ _ (us' i).1 (hu (Nat.le_succ i)) (us' (i + 1)).2
        refine this.trans (le_of_eq ?_)
        simp only [Nat.succ_eq_add_one]
        ring
    _ = (L * u n + e (u n) / L) / 2 - (L * u 0 + e (u 0) / L) / 2 :=
        Finset.sum_range_sub (fun i => (L * u i + e (u i) / L) / 2) n
    _ ≤ L := by
        have a1 := mono _ _ (us' n).1 (us' n).2 le_rfl
        have a2 := mono _ _ le_rfl (us' 0).1 (us' 0).2
        have a3 : (e (u n) - e (u 0)) / L ≤ L := by
          rw [div_le_iff₀ hL]
          nlinarith
        have a4 : L * (u n - u 0) ≤ L * 1 :=
          mul_le_mul_of_nonneg_left (by linarith [(us' n).2, (us' 0).1]) hL.le
        rw [sub_div] at a3
        linarith

theorem within_segment {A : Set E} {p q : E}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, p + t • (q - p) ∈ A) : Within A p q ‖q - p‖ := by
  refine ⟨fun t => p + t • (q - p), by fun_prop, by simp, by simp, h, ?_⟩
  have hl : LipschitzWith ‖q - p‖₊ (fun t : ℝ => p + t • (q - p)) := by
    refine LipschitzWith.of_dist_le_mul fun s t => ?_
    rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, mul_comm,
      coe_nnnorm]
  have hid : eVariationOn (id : ℝ → ℝ) (Icc 0 1) ≤ ENNReal.ofReal (1 - 0) := by
    have h := (monotone_id.monotoneOn (Icc (0 : ℝ) 1)).eVariationOn_eq
      (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
    rw [inter_self] at h
    exact h.le
  have := (hl.lipschitzOnWith (s := univ)).comp_eVariationOn_le (g := (id : ℝ → ℝ))
    (s := Icc 0 1) (mapsTo_univ _ _)
  refine this.trans ?_
  calc (‖q - p‖₊ : ℝ≥0∞) * eVariationOn (id : ℝ → ℝ) (Icc 0 1)
      ≤ ‖q - p‖₊ * ENNReal.ofReal (1 - 0) := by gcongr
    _ = ENNReal.ofReal ‖q - p‖ := by
        rw [sub_zero, ENNReal.ofReal_one, mul_one, ofReal_norm]
        rfl

/-- **Fact 1.** A curve outside a closed convex body can be pushed onto its boundary
without getting longer. -/
theorem Within.push [CompleteSpace E] {K : Set E} (hK : Convex ℝ K) (hc : IsClosed K) {p q : E}
    {L : ℝ} (h : Within (interior K)ᶜ p q L) (hp : p ∈ K) (hq : q ∈ K) :
    Within (frontier K) p q L := by
  have ex : ∀ x : E, ∃ y ∈ K, ∀ w ∈ K, inner ℝ (x - y) (w - y) ≤ 0 := by
    intro x
    obtain ⟨y, hy, e⟩ := exists_norm_eq_iInf_of_complete_convex ⟨p, hp⟩ hc.isComplete hK x
    exact ⟨y, hy, (norm_eq_iInf_iff_real_inner_le_zero hK hy).1 e⟩
  choose π πK πi using ex
  have fix : ∀ x ∈ K, π x = x := by
    intro x hx
    have := πi x x hx
    rw [real_inner_self_eq_norm_sq] at this
    have : ‖x - π x‖ = 0 := by nlinarith [norm_nonneg (x - π x)]
    rw [norm_eq_zero, sub_eq_zero] at this
    exact this.symm
  have lip : LipschitzWith 1 π := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
    have a := πi x (π y) (πK y)
    have b := πi y (π x) (πK x)
    have key : ‖π x - π y‖ ^ 2 ≤ inner ℝ (x - y) (π x - π y) := by
      rw [← real_inner_self_eq_norm_sq]
      have : inner ℝ (x - y) (π x - π y) - inner ℝ (π x - π y) (π x - π y)
          = - inner ℝ (x - π x) (π y - π x) - inner ℝ (y - π y) (π x - π y) := by
        simp only [inner_sub_left, inner_sub_right]
        ring
      linarith
    have cs := real_inner_le_norm (x - y) (π x - π y)
    by_contra hlt
    push Not at hlt
    nlinarith [norm_nonneg (x - y), norm_nonneg (π x - π y)]
  have front : ∀ x ∈ (interior K)ᶜ, π x ∈ frontier K := by
    intro x hx
    rw [frontier, hc.closure_eq]
    refine ⟨πK x, fun hin => hx ?_⟩
    have cont : Filter.Tendsto (fun s : ℝ => π x + s • (x - π x)) (nhds 0) (nhds (π x)) := by
      have : Continuous fun s : ℝ => π x + s • (x - π x) := by fun_prop
      simpa using this.tendsto 0
    have ev := cont.eventually (isOpen_interior.mem_nhds hin)
    obtain ⟨δ, δ0, hδ⟩ := Metric.eventually_nhds_iff.1 ev
    have m := interior_subset (hδ (y := δ / 2) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
      linarith))
    have := πi x _ m
    rw [add_sub_cancel_left, inner_smul_right, real_inner_self_eq_norm_sq] at this
    have : ‖x - π x‖ = 0 := by
      have h2 : ‖x - π x‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖x - π x‖]
      nlinarith [norm_nonneg (x - π x)]
    rw [norm_eq_zero, sub_eq_zero] at this
    rwa [this]
  obtain ⟨c, h1, h2, h3, h4, h5⟩ := h
  refine ⟨π ∘ c, lip.continuous.comp_continuousOn h1, by simp [h2, fix p hp],
    by simp [h3, fix q hq], fun t ht => front _ (h4 t ht), le_trans ?_ h5⟩
  simpa using (lip.lipschitzOnWith (s := univ)).comp_eVariationOn_le (g := c) (s := Icc 0 1)
    (mapsTo_univ _ _)

end Roundness
