import CirclePacking.TurningLeaf
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Few points lie near the wall

Unit disks around points at mutual distances at least 2 do not overlap. Comparing areas, a set of such points in the
disk of radius `b` has at most `8 b` points farther than `b - 2` from the middle, and at most `(b + 1)²` in all.
-/

namespace CirclePacking.Turning

open Real Finset MeasureTheory

lemma balls_volume {Y : Finset ℂ} (sep : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → 4 ≤ nsq (x - y)) :
    volume (⋃ x ∈ Y, Metric.ball x 1) = Y.card * NNReal.pi := by
  rw [measure_biUnion_finset ?_ (fun _ _ => measurableSet_ball)]
  · simp [Complex.volume_ball]
  · intro x hx y hy hxy
    refine Metric.ball_disjoint_ball ?_
    rw [dist_eq_norm]; linarith [four_le' (sep x hx y hy hxy)]
where
  four_le' {a b : ℂ} (h : 4 ≤ nsq (a - b)) : 2 ≤ ‖a - b‖ := two_le_norm.2 h

lemma card_near {Y : Finset ℂ} {b : ℝ} (hb : 100 ≤ b) (sep : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → 4 ≤ nsq (x - y))
    (disk : ∀ x ∈ Y, nsq x ≤ b ^ 2) (near : ∀ x ∈ Y, b - 2 < ‖x‖) : (Y.card : ℝ) ≤ 8 * b := by
  have h1 : volume (⋃ x ∈ Y, Metric.ball x 1) + volume (Metric.ball (0 : ℂ) (b - 3)) ≤
      volume (Metric.ball (0 : ℂ) (b + 1)) := by
    rw [← measure_union _ measurableSet_ball]
    · refine measure_mono (Set.union_subset (Set.iUnion₂_subset fun x hx => ?_) (Metric.ball_subset_ball (by linarith)))
      refine Metric.ball_subset_ball' ?_
      have := disk x hx
      rw [nsq_eq] at this
      rw [dist_zero_right]; linarith [le_of_sq_le_sq this (by linarith : 0 ≤ b)]
    · rw [Set.disjoint_iUnion₂_left]
      intro x hx
      refine Metric.ball_disjoint_ball ?_
      rw [dist_zero_right]; linarith [near x hx]
  rw [balls_volume sep, Complex.volume_ball, Complex.volume_ball] at h1
  have e : ((Y.card : ENNReal) * NNReal.pi + ENNReal.ofReal (b - 3) ^ 2 * NNReal.pi) =
      ENNReal.ofReal ((Y.card + (b - 3) ^ 2) * π) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by linarith), add_mul,
      show ENNReal.ofReal π = NNReal.pi from ENNReal.ofReal_coe_nnreal (p := NNReal.pi)]
  have e' : ENNReal.ofReal (b + 1) ^ 2 * NNReal.pi = ENNReal.ofReal ((b + 1) ^ 2 * π) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by linarith)]
    congr 1; exact (ENNReal.ofReal_coe_nnreal (p := NNReal.pi)).symm
  rw [e, e', ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  have := le_of_mul_le_mul_right h1 pi_pos
  nlinarith

lemma card_all {Y : Finset ℂ} {b : ℝ} (hb : 0 ≤ b) (sep : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → 4 ≤ nsq (x - y))
    (disk : ∀ x ∈ Y, nsq x ≤ b ^ 2) : (Y.card : ℝ) ≤ (b + 1) ^ 2 := by
  have h1 : volume (⋃ x ∈ Y, Metric.ball x 1) ≤ volume (Metric.ball (0 : ℂ) (b + 1)) := by
    refine measure_mono (Set.iUnion₂_subset fun x hx => ?_)
    refine Metric.ball_subset_ball' ?_
    have := disk x hx
    rw [nsq_eq] at this
    rw [dist_zero_right]; linarith [le_of_sq_le_sq this hb]
  rw [balls_volume sep, Complex.volume_ball] at h1
  have e : ((Y.card : ENNReal) * NNReal.pi) = ENNReal.ofReal (Y.card * π) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
    congr 1; exact (ENNReal.ofReal_coe_nnreal (p := NNReal.pi)).symm
  have e' : ENNReal.ofReal (b + 1) ^ 2 * NNReal.pi = ENNReal.ofReal ((b + 1) ^ 2 * π) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by linarith)]
    congr 1; exact (ENNReal.ofReal_coe_nnreal (p := NNReal.pi)).symm
  rw [e, e', ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  exact le_of_mul_le_mul_right h1 pi_pos

end CirclePacking.Turning
