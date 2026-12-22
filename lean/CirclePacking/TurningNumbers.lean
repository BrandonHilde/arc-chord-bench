import CirclePacking.TurningTilt
import CirclePacking.TurningInterior
import CirclePacking.TurningWall

/-!
# What a leaf costs: the numbers

A leaf of length `l`, with its middle at distance `μ` from the middle of the disk of radius `b ≥ 10`, has the parts `w`
along the wall and `u` across it. It is seen from the middle under the angle `ψ`, and the area between it and the wall
is `(b² ψ - w μ)/2`. The waste behind the leaf,

  `(b² ψ - w μ)/2 + (√3/2) b ψ - √3 - t l`,

taken `2 π K` times and together with `10 J ψ`, pays for the tilt of the leaf and for the area:

* `flat_num`: when the leaf is tilted by at most 60 degrees. This is `wall_inequality` with a lot to spare;
* `steep_num`: when it is tilted by more. Then it is tilted by at most `60° + O(1/b)`, and there is little to spare.
-/

namespace CirclePacking.Turning

open Real

/-! ### The numbers of a leaf -/

/-- `w`, `u`: the parts of the leaf along and across the wall, `μ = 1/q` the distance of its middle, `ψ` its angle. -/
lemma psi_base {w μ q l ψ : ℝ} (hq : q * μ = 1) (q0 : 0 < q) (hw : 0 < w) (hz : l ^ 2 * q ^ 2 / 4 < 1)
    (hψ : ψ = arctan (w * μ / (μ ^ 2 - l ^ 2 / 4))) :
    w * q * ((1 - l ^ 2 * q ^ 2 / 4) ^ 2 - w ^ 2 * q ^ 2 / 3) ≤ ψ * (1 - l ^ 2 * q ^ 2 / 4) ^ 3 := by
  obtain ⟨z, hz'⟩ : ∃ z, z = l ^ 2 * q ^ 2 / 4 := ⟨_, rfl⟩
  rw [← hz'] at hz ⊢
  have z1 : 0 < 1 - z := by linarith
  have μ0 : μ = 1 / q := by field_simp; linarith
  have e : w * μ / (μ ^ 2 - l ^ 2 / 4) = w * q / (1 - z) := by
    have : μ ^ 2 - l ^ 2 / 4 = (1 - z) / q ^ 2 := by rw [μ0, hz']; field_simp
    rw [this, μ0]; field_simp
  have h := arctan_ge (z := w * q / (1 - z)) (by positivity)
  rw [← e, ← hψ, e] at h
  have h1 := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (1 - z) ^ 3)
  refine le_trans (le_of_eq ?_) h1
  field_simp

/-- Cancel the factor `(1 - z)³`. -/
lemma cancel {A B ψ z y : ℝ} (z1 : z < 1) (hA : 0 ≤ A) (h : y ≤ ψ * (1 - z) ^ 3) (h1 : B * (1 - z) ^ 3 ≤ A * y) :
    B ≤ A * ψ := by
  have z0 : 0 < (1 - z) ^ 3 := pow_pos (by linarith) 3
  have := mul_le_mul_of_nonneg_left h hA
  exact le_of_mul_le_mul_right (by linarith) z0

lemma poly_a {z W : ℝ} (z0 : 0 < z) (z1 : z ≤ 1 / 16) (hW : W ≤ z) : (1 - z) ^ 3 ≤ (1 - z) ^ 2 - W / 3 := by
  have e : (1 - z) ^ 2 - W / 3 - (1 - z) ^ 3 = (z - W) / 3 + z * (2 / 3 - 2 * z + z ^ 2) := by ring
  have : 0 ≤ z * (2 / 3 - 2 * z + z ^ 2) := mul_nonneg z0.le (by linarith [sq_nonneg z])
  linarith

lemma poly_b {v z W : ℝ} (z0 : 0 < z) (z1 : z ≤ 1 / 16) (v0 : 0 ≤ v) (v1 : v ≤ 1 / 2) (hW : W ≤ z) :
    (1 + v + 2 * z - W / 3 + 2 / 3 * z * v) * (1 - z) ^ 3 ≤ (1 + v + z) * ((1 - z) ^ 2 - W / 3) := by
  have e : (1 + v + z) * ((1 - z) ^ 2 - W / 3) - (1 + v + 2 * z - W / 3 + 2 / 3 * z * v) * (1 - z) ^ 3 =
      (z - W) / 3 * (v + 4 * z - 3 * z ^ 2 + z ^ 3) +
        z ^ 2 * (2 / 3 - 3 * z + 5 / 3 * z ^ 2 - v * z + 2 / 3 * v * z ^ 2) := by ring
  have zz : z * z ≤ z * (1 / 16) := mul_le_mul_of_nonneg_left z1 z0.le
  have vz : v * z ≤ 1 / 2 * z := mul_le_mul_of_nonneg_right v1 z0.le
  have k1 : 0 ≤ (z - W) / 3 * (v + 4 * z - 3 * z ^ 2 + z ^ 3) :=
    mul_nonneg (by linarith) (by linarith [pow_pos z0 3])
  have k2 : 0 ≤ z ^ 2 * (2 / 3 - 3 * z + 5 / 3 * z ^ 2 - v * z + 2 / 3 * v * z ^ 2) :=
    mul_nonneg (by positivity) (by linarith [mul_nonneg v0 (sq_nonneg z), sq_nonneg z])
  linarith

lemma poly_c {v z W : ℝ} (z0 : 0 < z) (z1 : z ≤ 1 / 16) (v0 : 0 ≤ v) (v1 : v ≤ 1 / 2) (hW : W ≤ z)
    (hv : 3 * z ≤ v ^ 2) : (1 + v / 2 + 2 / 3 * z) * (1 - z) ^ 3 ≤ (1 + v / 2) * ((1 - z) ^ 2 - W / 3) := by
  have e : (1 + v / 2) * ((1 - z) ^ 2 - W / 3) - (1 + v / 2 + 2 / 3 * z) * (1 - z) ^ 3 =
      (z - W) / 3 * (1 + v / 2) + z * (v / 3 - v * z + v * z ^ 2 / 2 - z ^ 2 + 2 / 3 * z ^ 3) := by ring
  have k1 : 0 ≤ (z - W) / 3 * (1 + v / 2) := mul_nonneg (by linarith) (by linarith)
  have k2 : 0 ≤ z * (v / 3 - v * z + v * z ^ 2 / 2 - z ^ 2 + 2 / 3 * z ^ 3) := by
    refine mul_nonneg z0.le ?_
    have a1 : z * z ≤ 1 / 16 * (v ^ 2 / 3) := mul_le_mul z1 (by linarith) z0.le (by norm_num)
    have a2 : v * z ≤ v * (1 / 16) := mul_le_mul_of_nonneg_left z1 v0
    have a3 : v * v ≤ 1 / 2 * v := mul_le_mul_of_nonneg_right v1 v0
    have a4 : 0 ≤ v * z ^ 2 := by positivity
    have a5 : 0 < z ^ 3 := by positivity
    linarith
  linarith

lemma poly_d {v z : ℝ} (z0 : 0 < z) (z1 : z ≤ 1 / 16) (v0 : 0 ≤ v) (v1 : v ≤ 0.434) :
    (1 + v + 0.25 * z) * (1 - z) ^ 3 ≤ (1 + v + z) * ((1 - z) ^ 2 - (4 * z - v ^ 2) / 3) := by
  have a1 : (1 - z) ^ 3 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have a2 : 0.25 * z * (1 - z) ^ 3 ≤ 0.25 * z * 1 := mul_le_mul_of_nonneg_left a1 (by positivity)
  have a4 : z * (2 + v) * (1 - 2 * z) ≤ z * (2 + v) * (1 - z) ^ 2 :=
    mul_le_mul_of_nonneg_left (by linarith [sq_nonneg z]) (by positivity)
  have a5 : 0 ≤ v ^ 2 * (v + z) := by positivity
  have a6 : z * (v * z) ≤ z * (0.434 * (1 / 16)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul v1 z1 z0.le (by norm_num)) z0.le
  have zz : z * z ≤ z * (1 / 16) := mul_le_mul_of_nonneg_left z1 z0.le
  have e : (1 + v + z) * ((1 - z) ^ 2 - (4 * z - v ^ 2) / 3) - (1 + v + 0.25 * z) * (1 - z) ^ 3 =
      z * (2 + v) * (1 - z) ^ 2 - 0.25 * z * (1 - z) ^ 3 - 4 / 3 * z - 4 / 3 * (v * z) - 4 / 3 * (z * z) + v ^ 2 / 3 +
        v ^ 2 * (v + z) / 3 := by ring
  linarith [sq_nonneg (v - 0.5 * z), mul_nonneg v0 z0.le]

lemma poly_e {v z : ℝ} (z0 : 0 < z) (z1 : z ≤ 1 / 16) (v0 : 0 ≤ v) (v1 : v ≤ 0.434) :
    (1 + 0.38 * v - 0.58 * z) * (1 - z) ^ 3 ≤ (1 + v / 2) * ((1 - z) ^ 2 - (4 * z - v ^ 2) / 3) := by
  have zz : z * z ≤ z * (1 / 16) := mul_le_mul_of_nonneg_left z1 z0.le
  have vz : v * z ≤ v * (1 / 16) := mul_le_mul_of_nonneg_left z1 v0
  have vz2 : v * z ≤ 0.434 * z := mul_le_mul_of_nonneg_right v1 z0.le
  have z3 : 0 < z ^ 3 := by positivity
  have a1 : (1 - z) ^ 3 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have a2 : 0.38 * v * (1 - z) ^ 3 ≤ 0.38 * v * 1 := mul_le_mul_of_nonneg_left a1 (by positivity)
  have a3 : 1 - 3 * z ≤ (1 - z) ^ 3 := by
    have : (1 - z) ^ 3 - (1 - 3 * z) = z ^ 2 * (3 - z) := by ring
    linarith [mul_nonneg (sq_nonneg z) (by linarith : (0 : ℝ) ≤ 3 - z)]
  have a4 : 0.58 * z * (1 - 3 * z) ≤ 0.58 * z * (1 - z) ^ 3 := mul_le_mul_of_nonneg_left a3 (by positivity)
  have a5 : 0 ≤ v ^ 2 * v := by positivity
  have e : (1 + v / 2) * ((1 - z) ^ 2 - (4 * z - v ^ 2) / 3) - (1 + 0.38 * v - 0.58 * z) * (1 - z) ^ 3 =
      z - 2 * (z * z) + z ^ 3 + v / 2 * (1 - z) ^ 2 - 4 / 3 * z - 2 / 3 * (v * z) + v ^ 2 / 3 + v ^ 2 * v / 6 -
        0.38 * v * (1 - z) ^ 3 + 0.58 * z * (1 - z) ^ 3 := by ring
  have a6 : v / 2 * (1 - 2 * z) ≤ v / 2 * (1 - z) ^ 2 :=
    mul_le_mul_of_nonneg_left (by linarith [sq_nonneg z]) (by positivity)
  linarith [sq_nonneg v]

/-- Lower bounds for a leaf tilted by at least 60 degrees. -/
lemma psi_steep {w u μ q l b ψ : ℝ} (hq : q * μ = 1) (q0 : 0 < q) (q8 : q ≤ 1 / 8) (hw : 0 < w) (hl : w ^ 2 + u ^ 2 = l ^ 2)
    (l0 : 0 < l) (l4 : l < 4) (st : √3 * w ≤ u) (hb : 0 < b) (hE : μ ^ 2 + u * μ + l ^ 2 / 4 ≤ b ^ 2)
    (hψ : ψ = arctan (w * μ / (μ ^ 2 - l ^ 2 / 4))) :
    w * q ≤ ψ ∧ u * w + q * (w * l ^ 2 / 2 - w ^ 3 / 3) + q ^ 2 * (w * u * l ^ 2 / 6) ≤ b ^ 2 * ψ - w * μ ∧
      w * (1 + u * q / 2 + l ^ 2 * q ^ 2 / 6) ≤ b * ψ := by
  have hs := sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have u0 : 0 < u := lt_of_lt_of_le (by positivity) st
  have μ0 : 0 < μ := by by_contra hh; push Not at hh; nlinarith
  have hu2 : 3 * w ^ 2 ≤ u ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) st 2
    rw [mul_pow, hs] at this; exact this
  have u4 : u ≤ 4 := by nlinarith
  have lq : l * q ≤ 1 / 2 := by nlinarith
  obtain ⟨z, hz⟩ : ∃ z, z = l ^ 2 * q ^ 2 / 4 := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = w ^ 2 * q ^ 2 := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = u * q := ⟨_, rfl⟩
  have z0 : 0 < z := by rw [hz]; positivity
  have z1 : z ≤ 1 / 16 := by
    have : (l * q) ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ (by positivity) lq 2
    rw [hz]; linarith [mul_pow l q 2]
  have W0 : 0 < W := by rw [hW]; positivity
  have v0 : 0 < v := by rw [hv]; positivity
  have v1 : v ≤ 1 / 2 := by rw [hv]; nlinarith
  have hzW : 4 * z = W + v ^ 2 := by rw [hz, hW, hv]; linear_combination (-q ^ 2) * hl
  have hWv : 3 * W ≤ v ^ 2 := by rw [hW, hv, mul_pow]; nlinarith [mul_le_mul_of_nonneg_right hu2 (sq_nonneg q)]
  have hWz : W ≤ z := by linarith
  have hzv : 3 * z ≤ v ^ 2 := by linarith
  have P := psi_base hq q0 hw (by rw [← hz]; linarith) hψ
  rw [← hz, ← hW] at P
  have wq : 0 < w * q := by positivity
  have wμ : 0 < w * μ := by positivity
  have zc : 0 ≤ (1 - z) ^ 3 := pow_nonneg (by linarith) 3
  have ψ0 : 0 < ψ := by
    by_contra hh; push Not at hh
    have h1 : 0 < w * q * ((1 - z) ^ 2 - W / 3) :=
      mul_pos wq (lt_of_lt_of_le (pow_pos (by linarith) 3) (poly_a z0 z1 hWz))
    linarith [mul_nonneg (neg_nonneg.2 hh) zc]
  refine ⟨?_, ?_, ?_⟩
  · have := cancel (A := 1) (B := w * q) (by linarith) zero_le_one P (by
      rw [one_mul]; exact mul_le_mul_of_nonneg_left (poly_a z0 z1 hWz) wq.le)
    linarith
  · have h1 : (μ ^ 2 + u * μ + l ^ 2 / 4) * ψ ≤ b ^ 2 * ψ := mul_le_mul_of_nonneg_right hE ψ0.le
    have h2 := cancel (A := μ ^ 2 + u * μ + l ^ 2 / 4) (B := w * μ * (1 + v + 2 * z - W / 3 + 2 / 3 * z * v))
      (by linarith : z < 1) (by positivity) P (by
        have e : (μ ^ 2 + u * μ + l ^ 2 / 4) * (w * q * ((1 - z) ^ 2 - W / 3)) =
            w * μ * ((1 + v + z) * ((1 - z) ^ 2 - W / 3)) := by
          have e1 : (μ ^ 2 + u * μ + l ^ 2 / 4) * q = μ * (1 + v + z) := by
            rw [hv, hz]
            linear_combination (μ - l ^ 2 / 4 * q) * hq
          linear_combination w * ((1 - z) ^ 2 - W / 3) * e1
        rw [e, mul_assoc]
        exact mul_le_mul_of_nonneg_left (poly_b z0 z1 v0.le v1 hWz) wμ.le)
    have e2 : w * μ * (1 + v + 2 * z - W / 3 + 2 / 3 * z * v) =
        w * μ + (u * w + q * (w * l ^ 2 / 2 - w ^ 3 / 3) + q ^ 2 * (w * u * l ^ 2 / 6)) := by
      rw [hv, hz, hW]
      linear_combination (w * u + q * (w * l ^ 2 / 2 - w ^ 3 / 3) + q ^ 2 * (w * u * l ^ 2 / 6)) * hq
    linarith
  · have b1 : μ * (1 + v / 2) ≤ b := by
      apply le_of_sq_le_sq _ hb.le
      refine le_trans ?_ hE
      have e3 : μ * (1 + v / 2) = μ + u / 2 := by rw [hv]; linear_combination (u / 2) * hq
      rw [e3]; nlinarith
    have h1 : μ * (1 + v / 2) * ψ ≤ b * ψ := mul_le_mul_of_nonneg_right b1 ψ0.le
    refine le_trans (cancel (A := μ * (1 + v / 2)) (by linarith : z < 1) (by positivity) P ?_) h1
    have e : μ * (1 + v / 2) * (w * q * ((1 - z) ^ 2 - W / 3)) = w * ((1 + v / 2) * ((1 - z) ^ 2 - W / 3)) := by
      linear_combination (1 + v / 2) * w * ((1 - z) ^ 2 - W / 3) * hq
    have e4 : w * (1 + u * q / 2 + l ^ 2 * q ^ 2 / 6) * (1 - z) ^ 3 = w * ((1 + v / 2 + 2 / 3 * z) * (1 - z) ^ 3) := by
      rw [hv, hz]; ring
    rw [e, e4]
    exact mul_le_mul_of_nonneg_left (poly_c z0 z1 v0.le v1 hWz hzv) hw.le

/-- Lower bounds for a leaf tilted by at most 60 degrees. -/
lemma psi_flat {w u μ q l b ψ : ℝ} (hq : q * μ = 1) (q0 : 0 < q) (q8 : q ≤ 1 / 8) (hw : 0 < w) (u0 : 0 ≤ u)
    (hl : w ^ 2 + u ^ 2 = l ^ 2) (l0 : 0 < l) (l4 : l < 4) (st : u ≤ √3 * w) (hb : 0 < b)
    (hE : μ ^ 2 + u * μ + l ^ 2 / 4 ≤ b ^ 2) (hψ : ψ = arctan (w * μ / (μ ^ 2 - l ^ 2 / 4))) :
    0.96 * (w * q) ≤ ψ ∧ u * w + 0.0625 * l ^ 2 * (w * q) ≤ b ^ 2 * ψ - w * μ ∧
      w + w * q * (0.38 * u - 0.145 * (l ^ 2 * q)) ≤ b * ψ := by
  have hs := sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have μ0 : 0 < μ := by by_contra hh; push Not at hh; nlinarith
  have hu2 : u ^ 2 ≤ 3 * w ^ 2 := by
    have := pow_le_pow_left₀ u0 st 2
    rw [mul_pow, hs] at this; exact this
  have lq : l * q ≤ 1 / 2 := by nlinarith
  obtain ⟨z, hz⟩ : ∃ z, z = l ^ 2 * q ^ 2 / 4 := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = w ^ 2 * q ^ 2 := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = u * q := ⟨_, rfl⟩
  have z0 : 0 < z := by rw [hz]; positivity
  have z1 : z ≤ 1 / 16 := by
    have : (l * q) ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ (by positivity) lq 2
    rw [hz]; linarith [mul_pow l q 2]
  have W0 : 0 < W := by rw [hW]; positivity
  have v0 : 0 ≤ v := by rw [hv]; positivity
  have hzW : W = 4 * z - v ^ 2 := by rw [hz, hW, hv]; linear_combination (q ^ 2) * hl
  have hvz : v ^ 2 ≤ 3 * z := by
    have : v ^ 2 ≤ 3 * W := by rw [hW, hv, mul_pow]; nlinarith [mul_le_mul_of_nonneg_right hu2 (sq_nonneg q)]
    linarith
  have v1 : v ≤ 0.434 := by nlinarith
  have P := psi_base hq q0 hw (by rw [← hz]; linarith) hψ
  rw [← hz, ← hW] at P
  have wq : 0 < w * q := by positivity
  have wμ : 0 < w * μ := by positivity
  have zc : 0 ≤ (1 - z) ^ 3 := pow_nonneg (by linarith) 3
  have ψ0 : 0 < ψ := by
    by_contra hh; push Not at hh
    have h1 : 0 < w * q * ((1 - z) ^ 2 - W / 3) := mul_pos wq (by linarith [sq_nonneg v, sq_nonneg z])
    linarith [mul_nonneg (neg_nonneg.2 hh) zc]
  refine ⟨?_, ?_, ?_⟩
  · have := cancel (A := 1) (B := 0.96 * (w * q)) (by linarith) zero_le_one P (by
      rw [one_mul, mul_comm (0.96 : ℝ), mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ wq.le
      have e : (1 - z) ^ 2 - W / 3 - 0.96 * (1 - z) ^ 3 =
          0.04 + z * (0.88 - 1.88 * z + 0.96 * z ^ 2) - 4 / 3 * z + v ^ 2 / 3 := by rw [hzW]; ring
      have : 0 ≤ z * (0.88 - 1.88 * z + 0.96 * z ^ 2 - (0.88 - 1.88 / 16)) :=
        mul_nonneg z0.le (by linarith [sq_nonneg z])
      linarith [sq_nonneg v])
    linarith
  · have h1 : (μ ^ 2 + u * μ + l ^ 2 / 4) * ψ ≤ b ^ 2 * ψ := mul_le_mul_of_nonneg_right hE ψ0.le
    have h2 := cancel (A := μ ^ 2 + u * μ + l ^ 2 / 4) (B := w * μ * (1 + v + 0.25 * z))
      (by linarith : z < 1) (by positivity) P (by
        have e : (μ ^ 2 + u * μ + l ^ 2 / 4) * (w * q * ((1 - z) ^ 2 - W / 3)) =
            w * μ * ((1 + v + z) * ((1 - z) ^ 2 - W / 3)) := by
          have e1 : (μ ^ 2 + u * μ + l ^ 2 / 4) * q = μ * (1 + v + z) := by
            rw [hv, hz]
            linear_combination (μ - l ^ 2 / 4 * q) * hq
          linear_combination w * ((1 - z) ^ 2 - W / 3) * e1
        rw [e, mul_assoc]
        rw [hzW]; exact mul_le_mul_of_nonneg_left (poly_d z0 z1 v0 v1) wμ.le)
    have e2 : w * μ * (1 + v + 0.25 * z) = w * μ + (u * w + 0.0625 * l ^ 2 * (w * q)) := by
      rw [hv, hz]
      linear_combination (w * u + 0.0625 * l ^ 2 * w * q) * hq
    linarith
  · have b1 : μ * (1 + v / 2) ≤ b := by
      apply le_of_sq_le_sq _ hb.le
      refine le_trans ?_ hE
      have e3 : μ * (1 + v / 2) = μ + u / 2 := by rw [hv]; linear_combination (u / 2) * hq
      rw [e3]; nlinarith
    have h1 : μ * (1 + v / 2) * ψ ≤ b * ψ := mul_le_mul_of_nonneg_right b1 ψ0.le
    refine le_trans (cancel (A := μ * (1 + v / 2)) (by linarith : z < 1) (by positivity) P ?_) h1
    have e : μ * (1 + v / 2) * (w * q * ((1 - z) ^ 2 - W / 3)) = w * ((1 + v / 2) * ((1 - z) ^ 2 - W / 3)) := by
      linear_combination (1 + v / 2) * w * ((1 - z) ^ 2 - W / 3) * hq
    have e4 : (w + w * q * (0.38 * u - 0.145 * (l ^ 2 * q))) * (1 - z) ^ 3 =
        w * ((1 + 0.38 * v - 0.58 * z) * (1 - z) ^ 3) := by
      rw [hv, hz]; ring
    rw [e, e4]
    rw [hzW]; exact mul_le_mul_of_nonneg_left (poly_e z0 z1 v0 v1) hw.le

/-! ### Steep leaves: the final inequality

A leaf tilted by more than 60 degrees has parts `c` and `s` along and across the direction at 60 degrees. The part `s`
is at most `q`, and `c = 2 - 0.251 s² + k` with `k ≥ 0` because the length is at least 2. -/

lemma st_a {r s k : ℝ} (r1 : 1.732 ≤ r) (r2 : r ≤ 1.7321) (hr : r ^ 2 = 3) (s0 : 0 ≤ s) (s8 : s ≤ 1 / 8) (k0 : 0 ≤ k) :
    -1.25 * s - 0.545 * s ^ 2 + 1.26 * k ≤ (r / 2 * (2 - 0.251 * s ^ 2 + k) + s / 2) *
      ((2 - 0.251 * s ^ 2 + k) / 2 - r / 2 * s) / 2 + r / 2 * ((2 - 0.251 * s ^ 2 + k) / 2 - r / 2 * s) - r := by
  obtain ⟨d, hd⟩ : ∃ d, d = k - 0.251 * s ^ 2 := ⟨_, rfl⟩
  have e : (r / 2 * (2 - 0.251 * s ^ 2 + k) + s / 2) * ((2 - 0.251 * s ^ 2 + k) / 2 - r / 2 * s) / 2 +
      r / 2 * ((2 - 0.251 * s ^ 2 + k) / 2 - r / 2 * s) - r =
      3 / 4 * (r * k) - 3 / 4 * 0.251 * (r * s ^ 2) + 1 / 8 * (r * d ^ 2) - 1 / 8 * (r * s ^ 2) - 5 / 4 * s -
        k * s / 4 + 0.251 / 4 * s ^ 3 := by
    rw [hd]
    linear_combination (-(2 - 0.251 * s ^ 2 + k) * s / 8 - s / 4) * hr
  have h1 : 1.732 * k ≤ r * k := mul_le_mul_of_nonneg_right r1 k0
  have h2 : r * s ^ 2 ≤ 1.7321 * s ^ 2 := mul_le_mul_of_nonneg_right r2 (sq_nonneg s)
  have h3 : 0 ≤ r * d ^ 2 := mul_nonneg (by linarith) (sq_nonneg d)
  have h4 : k * s ≤ k * (1 / 8) := mul_le_mul_of_nonneg_left s8 k0
  have h5 : 0 ≤ s ^ 3 := by positivity
  rw [e]; linarith [sq_nonneg s]

lemma st_b {r s k : ℝ} (r1 : 1.732 ≤ r) (r2 : r ≤ 1.7321) (hr : r ^ 2 = 3) (s0 : 0 ≤ s) (s8 : s ≤ 1 / 8) (k0 : 0 ≤ k)
    {w u l2 : ℝ} (hw : w = (2 - 0.251 * s ^ 2 + k) / 2 - r / 2 * s) (hu : u = r / 2 * (2 - 0.251 * s ^ 2 + k) + s / 2)
    (hl : l2 = (2 - 0.251 * s ^ 2 + k) ^ 2 + s ^ 2) :
    1.5833 - 0.8661 * s - 0.83 * s ^ 2 ≤ (w * l2 / 2 - w ^ 3 / 3) / 2 + r / 4 * (u * w) := by
  obtain ⟨e, he⟩ : ∃ e, e = k / 2 - 0.1255 * s ^ 2 := ⟨_, rfl⟩
  have hc : 2 - 0.251 * s ^ 2 + k = 2 * (1 + e) := by rw [he]; ring
  rw [hc] at hw hu hl
  have r3 : r ^ 3 = 3 * r := by linear_combination r * hr
  have E : (w * l2 / 2 - w ^ 3 / 3) / 2 + r / 4 * (u * w) =
      19 / 12 - r * s / 2 - 5 / 16 * s ^ 2 - r * s ^ 3 / 16 + e * (4 - 3 / 4 * (r * s) - s ^ 2 / 8) +
        e ^ 2 * (13 / 4 - r * s / 4 + 5 / 6 * e) := by
    rw [hw, hu, hl]
    linear_combination (-(1 / 8) * (1 + e) * s ^ 2 + (1 + e) ^ 2 / 4 - s ^ 2 / 16 - (1 + e) * r * s / 8) * hr +
      s ^ 3 / 48 * r3
  have h1 : r * s ≤ 1.7321 * s := mul_le_mul_of_nonneg_right r2 s0
  have h1' : 0 ≤ r * s := mul_nonneg (by linarith) s0
  have h2 : s ^ 2 ≤ 1 / 8 * s := by nlinarith
  have h3 : r * s ^ 3 ≤ 1.7321 * (1 / 8 * s ^ 2) :=
    mul_le_mul r2 (by nlinarith [sq_nonneg s]) (by positivity) (by norm_num)
  have h4 : -(0.1255 * s ^ 2) ≤ e := by rw [he]; linarith
  have h5 : 0 ≤ 4 - 3 / 4 * (r * s) - s ^ 2 / 8 := by linarith
  have h6 : -(0.1255 * s ^ 2) * (4 - 3 / 4 * (r * s) - s ^ 2 / 8) ≤ e * (4 - 3 / 4 * (r * s) - s ^ 2 / 8) :=
    mul_le_mul_of_nonneg_right h4 h5
  have h7 : 0 ≤ e ^ 2 * (13 / 4 - r * s / 4 + 5 / 6 * e) := mul_nonneg (sq_nonneg e) (by linarith)
  have h8 : 0 ≤ s ^ 2 * (r * s) := by positivity
  have h9 : 0 ≤ s ^ 2 * s ^ 2 := by positivity
  rw [E]; linarith

/-- The cost of the tilt, `ℓ ≤ 2 + k`. -/
lemma st_d {q σ k : ℝ} (q0 : 0 < q) (q8 : q ≤ 1 / 8) (σ0 : 0 ≤ σ) (σ1 : σ ≤ 1) (k0 : 0 ≤ k) (k2 : k ≤ 2.01) :
    (2 + k) * ((2 + k) ^ 2 + 4 * σ) ≤ ((2 + 2 * σ) * (1 + q) + 5 * k) *
      (4 * (1 - 0.8661 * (σ * q) - 0.1256 * (σ * q) ^ 2 + k / 2) - 1.7321 * q * ((2 + k) ^ 2 / 2 - 2 * σ)) := by
  obtain ⟨E, hE⟩ : ∃ E, E = 4 * (1 - 0.8661 * (σ * q) - 0.1256 * (σ * q) ^ 2 + k / 2) -
    1.7321 * q * ((2 + k) ^ 2 / 2 - 2 * σ) := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, F = 4 - 3.4644 * q - 0.5024 * q ^ 2 := ⟨_, rfl⟩
  have σq : σ * q ≤ q := mul_le_of_le_one_left q0.le σ1
  have σq0 : 0 ≤ σ * q := mul_nonneg σ0 q0.le
  have h1 : (σ * q) ^ 2 ≤ q ^ 2 := pow_le_pow_left₀ σq0 σq 2
  have h2 : F + 1.34 * k ≤ E := by
    have a1 : q * (2 * k + k ^ 2 / 2) ≤ 1 / 8 * (2 * k + k ^ 2 / 2) := mul_le_mul_of_nonneg_right q8 (by positivity)
    have a2 : k ^ 2 ≤ 2.01 * k := by nlinarith
    rw [hE, hF]; linarith
  have h3 : 4 ≤ (1 + q) * F := by
    have a1 : q * q ≤ 1 / 8 * q := mul_le_mul_of_nonneg_right q8 q0.le
    have a2 : q * q * q ≤ 1 / 64 * q := by nlinarith
    rw [hF]; linarith
  have h4 : 3.55 ≤ F := by
    have a1 : q * q ≤ 1 / 8 * q := mul_le_mul_of_nonneg_right q8 q0.le
    rw [hF]; linarith
  rw [← hE]
  have h5 : ((2 + 2 * σ) * (1 + q) + 5 * k) * (F + 1.34 * k) ≤ ((2 + 2 * σ) * (1 + q) + 5 * k) * E :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have h6 : (2 + 2 * σ) * 4 ≤ (2 + 2 * σ) * ((1 + q) * F) := mul_le_mul_of_nonneg_left h3 (by linarith)
  have h7 : k * 3.55 ≤ k * F := mul_le_mul_of_nonneg_left h4 k0
  have h8 : 0 ≤ σ * k := mul_nonneg σ0 k0
  have h9 : 0 ≤ q * k * (2 + 2 * σ) := by positivity
  have h10 : k ^ 2 * k ≤ k ^ 2 * 2.01 := mul_le_mul_of_nonneg_left k2 (sq_nonneg k)
  have h11 : k ^ 2 ≤ 2.01 * k := by nlinarith
  have h12 : σ * k ≤ k := mul_le_of_le_one_left k0 σ1
  linarith

/-- The last step for steep leaves, at `k = 0` and divided by `q`. -/
lemma st_e {q σ : ℝ} (q0 : 0 ≤ q) (q8 : q ≤ 1 / 8) (σ0 : 0 ≤ σ) (σ1 : σ ≤ 1) :
    0 ≤ -1.25 * σ - 0.545 * σ ^ 2 * q + (1.5833 - 0.8661 * (σ * q) - 0.83 * (σ * q) ^ 2) + q * (1.1545 - σ * q) ∧
    0 ≤ (15.63 - 4.61 * q) * (-1.25 * σ - 0.545 * σ ^ 2 * q + (1.5833 - 0.8661 * (σ * q) - 0.83 * (σ * q) ^ 2) +
        q * (1.1545 - σ * q)) +
      4.61 * (-0.8661 - 0.7501 * (σ * q) - 0.11 * (σ * q) ^ 2 + q * (0.7499 - 0.44 * (σ * q) - 0.39 * (σ * q) ^ 2)) +
      5.265 * (1 - 0.8661 * (σ * q) - 0.1256 * (σ * q) ^ 2) - (2 + 2 * σ) * (1 + q) := by
  obtain ⟨a, ha⟩ : ∃ a, a = 1 - σ := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = 1 / 8 - q := ⟨_, rfl⟩
  have a0 : 0 ≤ a := by linarith
  have a1 : a ≤ 1 := by linarith
  have e0 : 0 ≤ e := by linarith
  have e1 : e ≤ 1 / 8 := by linarith
  obtain rfl : σ = 1 - a := by linarith
  obtain rfl : q = 1 / 8 - e := by linarith
  have h1 : e ^ 2 ≤ 1 / 8 * e := by nlinarith
  have h2 : e ^ 3 ≤ 1 / 64 * e := by nlinarith
  have h3 : a * e ≤ a * (1 / 8) := mul_le_mul_of_nonneg_left e1 a0
  have h4 : 0 ≤ a * e ^ 2 := by positivity
  have h5 : 0 ≤ a * e ^ 3 := by positivity
  have h6 : a ^ 2 ≤ a := by nlinarith
  have h7 : 0 ≤ a ^ 2 * e := by positivity
  have h8 : a ^ 2 * e ^ 2 ≤ a * (1 / 64) := mul_le_mul h6 (by nlinarith) (by positivity) a0
  have h9 : a ^ 2 * e ^ 3 ≤ a * (1 / 64) := mul_le_mul h6 (by nlinarith) (by positivity) a0
  have h10 : a * e ^ 2 ≤ a * (1 / 64) := mul_le_mul_of_nonneg_left (by nlinarith) a0
  have h11 : 0 ≤ a * e := by positivity
  have h12 : 0 ≤ a ^ 2 := by positivity
  have h13 : a ^ 2 * e ≤ a * (1 / 8) := mul_le_mul h6 e1 e0 a0
  have h14 : 0 ≤ a ^ 2 * e ^ 2 := by positivity
  constructor
  · ring_nf; linarith
  · ring_nf; linarith

lemma consts : 0.5265 ≤ J ∧ J ≤ 0.5267 ∧ 15.63 ≤ 2 * π * K ∧ 2 * π * K ≤ 15.64 := by
  have hs := sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hs' := sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have r1 : 1.73205 ≤ √3 := by rw [le_sqrt' (by norm_num)]; norm_num
  have r2 : √3 ≤ 1.73206 := ((sqrt_lt' (by norm_num)).2 (by norm_num)).le
  have w1 : 1.41421 ≤ √2 := by rw [le_sqrt' (by norm_num)]; norm_num
  have w2 : √2 ≤ 1.41422 := ((sqrt_lt' (by norm_num)).2 (by norm_num)).le
  have p1 := pi_gt_d4
  have p2 := pi_lt_d4
  have m1 : 0.31783 * 0.41421 ≤ (√3 - √2) * (√2 - 1) := mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
  have m2 : (√3 - √2) * (√2 - 1) ≤ 0.31785 * 0.41422 := mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
  have k1 : 2.48803 ≤ K := by unfold K; linarith
  have k2 : K ≤ 2.48805 := by unfold K; linarith
  have n1 : 3.1415 * 2.48803 ≤ π * K := mul_le_mul p1.le k1 (by norm_num) (by linarith)
  have n2 : π * K ≤ 3.1416 * 2.48805 := mul_le_mul p2.le k2 (by linarith) (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold J; linarith
  · unfold J; linarith
  · linarith
  · linarith

/-- Coordinates along and across the direction at 60 degrees. -/
lemma st_coord {w u l r s : ℝ} (r1 : 1.732 ≤ r) (hr : r ^ 2 = 3) (hw : 0 < w) (hl : w ^ 2 + u ^ 2 = l ^ 2) (l2 : 2 ≤ l)
    (l4 : l < 4) (st : r * w ≤ u) (hs : s = (u - r * w) / 2) (s8 : s ≤ 1 / 8) :
    ∃ k, 0 ≤ k ∧ k ≤ 2.01 ∧ l ≤ 2 + k ∧ w = (2 - 0.251 * s ^ 2 + k) / 2 - r / 2 * s ∧
      u = r / 2 * (2 - 0.251 * s ^ 2 + k) + s / 2 ∧ l ^ 2 = (2 - 0.251 * s ^ 2 + k) ^ 2 + s ^ 2 := by
  have s0 : 0 ≤ s := by rw [hs]; linarith
  obtain ⟨c, hc⟩ : ∃ c, c = (w + r * u) / 2 := ⟨_, rfl⟩
  have hc2 : c ^ 2 + s ^ 2 = l ^ 2 := by rw [hc, hs, ← hl]; linear_combination ((w ^ 2 + u ^ 2) / 4) * hr
  have c0 : 0 < c := by
    have : 0 < r * u := mul_pos (by linarith) (lt_of_lt_of_le (mul_pos (by linarith) hw) st)
    rw [hc]; linarith
  have ss : s ^ 2 ≤ 1 / 64 := by
    have := pow_le_pow_left₀ s0 s8 2
    linarith
  have h3 : s ^ 2 * s ^ 2 ≤ s ^ 2 * (1 / 64) := mul_le_mul_of_nonneg_left ss (sq_nonneg s)
  have h0 : 0 ≤ s ^ 2 := sq_nonneg s
  have c1 : 2 - 0.251 * s ^ 2 ≤ c := by
    apply le_of_sq_le_sq _ c0.le
    have l22 : 2 ^ 2 ≤ l ^ 2 := pow_le_pow_left₀ (by norm_num) l2 2
    have e : (2 - 0.251 * s ^ 2) ^ 2 = 4 - 1.004 * s ^ 2 + 0.063001 * (s ^ 2 * s ^ 2) := by ring
    rw [e]; linarith
  obtain ⟨k, hk⟩ : ∃ k, k = c - 2 + 0.251 * s ^ 2 := ⟨_, rfl⟩
  have k0 : 0 ≤ k := by linarith
  have e : 2 - 0.251 * s ^ 2 + k = c := by rw [hk]; ring
  refine ⟨k, k0, ?_, ?_, ?_, ?_, by rw [e, hc2]⟩
  · have : c ≤ 4 := by
      apply le_of_sq_le_sq _ (by norm_num)
      have := pow_le_pow_left₀ (by linarith) l4.le 2
      linarith
    linarith
  · apply le_of_sq_le_sq _ (by linarith)
    have h4 : 0 ≤ s ^ 2 * k := mul_nonneg h0 k0
    have e2 : (2 + k) ^ 2 - l ^ 2 = 0.004 * s ^ 2 + 0.502 * (s ^ 2 * k) - 0.063001 * (s ^ 2 * s ^ 2) := by
      rw [← hc2, ← e]; ring
    linarith
  · rw [e, hc, hs]; linear_combination (-w / 4) * hr
  · rw [e, hc, hs]; linear_combination (-u / 4) * hr

lemma st_uw {w u r s k : ℝ} (r1 : 1.732 ≤ r) (r2 : r ≤ 1.7321) (hr : r ^ 2 = 3) (s0 : 0 ≤ s) (s8 : s ≤ 1 / 8)
    (k0 : 0 ≤ k) (hw : w = (2 - 0.251 * s ^ 2 + k) / 2 - r / 2 * s)
    (hu : u = r / 2 * (2 - 0.251 * s ^ 2 + k) + s / 2) :
    1 - 0.8661 * s - 0.1256 * s ^ 2 + k / 2 ≤ w ∧ 1.732 - s - 0.9 * s ^ 2 ≤ u * w := by
  have rs : r * s ≤ 1.7321 * s := mul_le_mul_of_nonneg_right r2 s0
  have e : u * w = r + r * k - 0.251 * (r * s ^ 2) + r / 4 * (k - 0.251 * s ^ 2) ^ 2 - r * s ^ 2 / 4 - s -
      k * s / 2 + 0.1255 * s ^ 3 := by
    rw [hu, hw]; linear_combination (-(2 - 0.251 * s ^ 2 + k) * s / 4) * hr
  have h2 : r * s ^ 2 ≤ 1.7321 * s ^ 2 := mul_le_mul_of_nonneg_right r2 (sq_nonneg s)
  have h3 : 0 ≤ r / 4 * (k - 0.251 * s ^ 2) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have h4 : k * s ≤ k * (1 / 8) := mul_le_mul_of_nonneg_left s8 k0
  have h5 : 0 ≤ s ^ 3 := by positivity
  have h6 : 1.732 * k ≤ r * k := mul_le_mul_of_nonneg_right r1 k0
  constructor
  · rw [hw]; linarith [sq_nonneg s]
  · rw [e]; linarith [sq_nonneg s]

lemma st_c {w u l r s : ℝ} (r1 : 1.732 ≤ r) (s0 : 0 ≤ s) (s8 : s ≤ 1 / 8) (l2 : 2 ≤ l) (hw : 0 < w)
    (w1 : 1 - 0.8661 * s - 0.1256 * s ^ 2 ≤ w) (uw : 1.732 - s - 0.9 * s ^ 2 ≤ u * w) :
    1.1545 - s ≤ w * u * l ^ 2 / 12 + r / 12 * (w * l ^ 2) := by
  have l22 : 2 ^ 2 ≤ l ^ 2 := pow_le_pow_left₀ (by norm_num) l2 2
  have rw0 : 1.732 * w ≤ r * w := mul_le_mul_of_nonneg_right r1 hw.le
  have ss : s ^ 2 ≤ 1 / 8 * s := by rw [sq]; exact mul_le_mul_of_nonneg_right s8 s0
  have h1 : 3.4635 - 3 * s ≤ u * w + r * w := by linarith
  have h3 : (u * w + r * w) * 4 ≤ (u * w + r * w) * l ^ 2 := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  linarith

/-- The cost of the tilt. -/
lemma st_tilt {w l r s q σ k μ : ℝ} (r2 : r ≤ 1.7321) (q0 : 0 < q) (q8 : q ≤ 1 / 8) (hq : q * μ = 1)
    (μ0 : 0 < μ) (σ0 : 0 ≤ σ) (σ1 : σ ≤ 1) (hs : s = σ * q) (k0 : 0 ≤ k) (k2 : k ≤ 2.01) (l2 : 2 ≤ l) (lk : l ≤ 2 + k)
    (w1 : 1 - 0.8661 * s - 0.1256 * s ^ 2 + k / 2 ≤ w) :
    0 < μ * (4 * w - r * q * (l ^ 2 / 2 - 2 * σ)) ∧
      l * (l ^ 2 + 4 * σ) / (μ * (4 * w - r * q * (l ^ 2 / 2 - 2 * σ))) ≤ q * ((2 + 2 * σ) * (1 + q) + 5 * k) := by
  have E1 := st_d q0 q8 σ0 σ1 k0 k2
  rw [← hs] at E1
  obtain ⟨E, hE⟩ : ∃ E, E = 4 * (1 - 0.8661 * s - 0.1256 * s ^ 2 + k / 2) - 1.7321 * q * ((2 + k) ^ 2 / 2 - 2 * σ) :=
    ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = 4 * w - r * q * (l ^ 2 / 2 - 2 * σ) := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = (2 + 2 * σ) * (1 + q) + 5 * k := ⟨_, rfl⟩
  rw [← hE, ← hC] at E1
  rw [← hV, ← hC]
  have C0 : 0 < C := by rw [hC]; positivity
  have l22 : 2 ^ 2 ≤ l ^ 2 := pow_le_pow_left₀ (by norm_num) l2 2
  have ll : l ^ 2 ≤ (2 + k) ^ 2 := pow_le_pow_left₀ (by linarith) lk 2
  have num0 : 0 < (2 + k) * ((2 + k) ^ 2 + 4 * σ) := by positivity
  have E0 : 0 < E := pos_of_mul_pos_right (lt_of_lt_of_le num0 E1) C0.le
  have den : E ≤ V := by
    have h1 : r * q * (l ^ 2 / 2 - 2 * σ) ≤ 1.7321 * q * ((2 + k) ^ 2 / 2 - 2 * σ) :=
      mul_le_mul (mul_le_mul_of_nonneg_right r2 q0.le) (by linarith) (by linarith) (by positivity)
    rw [hE, hV]; linarith
  have V0 : 0 < V := lt_of_lt_of_le E0 den
  refine ⟨mul_pos μ0 V0, ?_⟩
  rw [div_le_iff₀ (mul_pos μ0 V0)]
  have h1 : l * (l ^ 2 + 4 * σ) ≤ (2 + k) * ((2 + k) ^ 2 + 4 * σ) :=
    mul_le_mul lk (by linarith) (by positivity) (by linarith)
  have h2 := mul_le_mul_of_nonneg_left den C0.le
  have e : q * C * (μ * V) = C * V := by linear_combination (C * V) * hq
  rw [e]; linarith

lemma t_le {l k : ℝ} (k0 : 0 ≤ k) (lk : l ≤ 2 + k) : t l ≤ 3 / 4 * k := by
  have h1 : max 0 (l - 2 * √2) ≤ k := max_le k0 (by linarith [sqrt2_bounds.1])
  have := min_le_right (1 / 2) (3 / 4 * max 0 (l - 2 * √2))
  unfold t; linarith

/-- The gain, with the area `X` and the rest `Z`. -/
lemma st_gain {w u l r s q k X Z : ℝ} (r1 : 1.732 ≤ r) (r2 : r ≤ 1.7321) (hr : r ^ 2 = 3) (q0 : 0 < q) (s0 : 0 ≤ s)
    (s8 : s ≤ 1 / 8) (k0 : 0 ≤ k) (l2 : 2 ≤ l) (lk : l ≤ 2 + k) (w0 : 0 < w)
    (hw : w = (2 - 0.251 * s ^ 2 + k) / 2 - r / 2 * s) (hu : u = r / 2 * (2 - 0.251 * s ^ 2 + k) + s / 2)
    (hl : l ^ 2 = (2 - 0.251 * s ^ 2 + k) ^ 2 + s ^ 2)
    (hX : X = u * w + q * (w * l ^ 2 / 2 - w ^ 3 / 3) + q ^ 2 * (w * u * l ^ 2 / 6))
    (hZ : Z = r / 2 * (w * (1 + u * q / 2 + l ^ 2 * q ^ 2 / 6)) - r - t l) :
    -1.25 * s - 0.545 * s ^ 2 + q * (1.5833 - 0.8661 * s - 0.83 * s ^ 2) + q ^ 2 * (1.1545 - s) + 0.51 * k ≤
      X / 2 + Z ∧
    -0.8661 - 0.7501 * s - 0.11 * s ^ 2 + q * (0.7499 - 0.44 * s - 0.39 * s ^ 2) - 0.32 * k ≤ Z := by
  have tk := t_le k0 lk
  obtain ⟨w1, uw1⟩ := st_uw r1 r2 hr s0 s8 k0 hw hu
  have A := st_a r1 r2 hr s0 s8 k0
  rw [← hw, ← hu] at A
  have B := mul_le_mul_of_nonneg_left (st_b r1 r2 hr s0 s8 k0 hw hu hl) q0.le
  have C := mul_le_mul_of_nonneg_left (st_c (u := u) r1 s0 s8 l2 w0 (by linarith) uw1) (sq_nonneg q)
  constructor
  · have e : X / 2 + Z = u * w / 2 + r / 2 * w - r + q * ((w * l ^ 2 / 2 - w ^ 3 / 3) / 2 + r / 4 * (u * w)) +
        q ^ 2 * (w * u * l ^ 2 / 12 + r / 12 * (w * l ^ 2)) - t l := by rw [hX, hZ]; ring
    rw [e]; linarith only [A, B, C, tk]
  · have ss : s ^ 2 ≤ 1 / 8 * s := by rw [sq]; exact mul_le_mul_of_nonneg_right s8 s0
    have h1 : 1.732 * (1 - 0.8661 * s - 0.1256 * s ^ 2 + k / 2) ≤ r * w :=
      mul_le_mul r1 w1 (by linarith) (by linarith)
    have h2 : 1.732 * (1.732 - s - 0.9 * s ^ 2) ≤ r * (u * w) := mul_le_mul r1 uw1 (by linarith) (by linarith)
    have h3 := mul_le_mul_of_nonneg_left h2 q0.le
    have h4 : 0 ≤ r / 2 * (w * (l ^ 2 * q ^ 2 / 6)) :=
      mul_nonneg (by linarith) (mul_nonneg w0.le (by positivity))
    have h5 : 0 ≤ q * s := mul_nonneg q0.le s0
    have h6 : 0 ≤ q * s ^ 2 := mul_nonneg q0.le (sq_nonneg s)
    have e : Z = r * w / 2 + q * (r * (u * w)) / 4 + r / 2 * (w * (l ^ 2 * q ^ 2 / 6)) - r - t l := by rw [hZ]; ring
    rw [e]; linarith only [h1, h3, h4, h5, h6, tk, r2, q0, s0, k0, sq_nonneg s]

/-- The sum. -/
lemma st_sum {P q s σ k w X Y Z D ψ' : ℝ} (P1 : 15.63 ≤ P) (q0 : 0 < q) (q8 : q ≤ 1 / 8) (σ0 : 0 ≤ σ) (σ1 : σ ≤ 1)
    (hs : s = σ * q) (k0 : 0 ≤ k) (w1 : 1 - 0.8661 * s - 0.1256 * s ^ 2 + k / 2 ≤ w) (hXY : X ≤ Y)
    (L1 : -1.25 * s - 0.545 * s ^ 2 + q * (1.5833 - 0.8661 * s - 0.83 * s ^ 2) + q ^ 2 * (1.1545 - s) + 0.51 * k ≤
      X / 2 + Z)
    (L2 : -0.8661 - 0.7501 * s - 0.11 * s ^ 2 + q * (0.7499 - 0.44 * s - 0.39 * s ^ 2) - 0.32 * k ≤ Z)
    (hD : D ≤ q * ((2 + 2 * σ) * (1 + q) + 5 * k)) (hψ : 5.265 * (w * q) ≤ ψ') :
    D + 4.61 * q * (Y / 2) ≤ P * (Y / 2 + Z) + ψ' := by
  obtain ⟨F1, F2⟩ := st_e q0.le q8 σ0 σ1
  rw [← hs] at F1 F2
  have G1 := mul_nonneg q0.le F1
  have G2 := mul_nonneg q0.le F2
  obtain ⟨L, hL⟩ : ∃ L, L = -1.25 * s - 0.545 * s ^ 2 + q * (1.5833 - 0.8661 * s - 0.83 * s ^ 2) +
    q ^ 2 * (1.1545 - s) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = -0.8661 - 0.7501 * s - 0.11 * s ^ 2 + q * (0.7499 - 0.44 * s - 0.39 * s ^ 2) := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = 1 - 0.8661 * s - 0.1256 * s ^ 2 := ⟨_, rfl⟩
  have e1 : q * (-1.25 * σ - 0.545 * σ ^ 2 * q + (1.5833 - 0.8661 * s - 0.83 * s ^ 2) + q * (1.1545 - s)) = L := by
    rw [hL, hs]; ring
  rw [e1] at G1
  have e2 : q * ((15.63 - 4.61 * q) * (-1.25 * σ - 0.545 * σ ^ 2 * q + (1.5833 - 0.8661 * s - 0.83 * s ^ 2) +
      q * (1.1545 - s)) +
      4.61 * (-0.8661 - 0.7501 * s - 0.11 * s ^ 2 + q * (0.7499 - 0.44 * s - 0.39 * s ^ 2)) +
      5.265 * (1 - 0.8661 * s - 0.1256 * s ^ 2) - (2 + 2 * σ) * (1 + q)) =
      (15.63 - 4.61 * q) * L + 4.61 * q * M + 5.265 * q * N - q * ((2 + 2 * σ) * (1 + q)) := by
    rw [← e1, hM, hN]; ring
  rw [e2] at G2
  rw [← hL] at L1
  rw [← hM] at L2
  rw [← hN] at w1
  have H1 : (15.63 - 4.61 * q) * (L + 0.51 * k) ≤ (P - 4.61 * q) * (X / 2 + Z) :=
    mul_le_mul (by linarith) L1 (by positivity) (by linarith)
  have H2 := mul_le_mul_of_nonneg_left L2 (by linarith : 0 ≤ 4.61 * q)
  have H3 := mul_le_mul_of_nonneg_left w1 (by linarith : 0 ≤ 5.265 * q)
  have H4 : q * k ≤ 1 / 8 * k := mul_le_mul_of_nonneg_right q8 k0
  have H5 : (P - 4.61 * q) * (X / 2) ≤ (P - 4.61 * q) * (Y / 2) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  linarith only [G2, H1, H2, H3, H4, H5, hD, hψ, k0]

/-- The area costs at most this much. -/
lemma area_cost {b q Y c : ℝ} (hb : 10 ≤ b) (Y0 : 0 ≤ Y) (h : 4.5267 ≤ c * q * (b - 1)) :
    (J + 4) * (Y / (2 * (b - 1))) ≤ c * q * (Y / 2) := by
  have h1 : (J + 4) / (b - 1) ≤ c * q := by
    rw [div_le_iff₀ (by linarith)]; linarith [consts.2.1]
  have h3 : (J + 4) * (Y / (2 * (b - 1))) = (J + 4) / (b - 1) * (Y / 2) := by
    have : b - 1 ≠ 0 := by linarith
    field_simp
  rw [h3]; exact mul_le_mul_of_nonneg_right h1 (by linarith)

/-- The cost of a leaf tilted by at least 60 degrees. The first term is the cost of the tilt. -/
theorem steep_num {w u μ l b ψ : ℝ} (hb : 10 ≤ b) (μ8 : 8 ≤ μ) (hw : 0 < w) (hl : w ^ 2 + u ^ 2 = l ^ 2) (l2 : 2 ≤ l)
    (l4 : l < 4) (st : √3 * w ≤ u) (st2 : u * μ ≤ √3 * (w * μ) + 2) (hE : μ ^ 2 + u * μ + l ^ 2 / 4 ≤ b ^ 2)
    (hψ : ψ = arctan (w * μ / (μ ^ 2 - l ^ 2 / 4))) :
    0 < 4 * (w * μ) - √3 * (l ^ 2 / 2 - (u * μ - √3 * (w * μ))) ∧
    l * (l ^ 2 + 2 * (u * μ - √3 * (w * μ))) / (4 * (w * μ) - √3 * (l ^ 2 / 2 - (u * μ - √3 * (w * μ)))) +
      (J + 4) * ((b ^ 2 * ψ - w * μ) / (2 * (b - 1))) ≤
      2 * π * K * ((b ^ 2 * ψ - w * μ) / 2 + √3 / 2 * (b * ψ) - √3 - t l) + 10 * J * ψ := by
  obtain ⟨J1, -, P1, -⟩ := consts
  have μ0 : 0 < μ := by linarith
  have b0 : 0 < b := by linarith
  obtain ⟨q, hq'⟩ : ∃ q, q = 1 / μ := ⟨_, rfl⟩
  have q0 : 0 < q := by rw [hq']; positivity
  have hq : q * μ = 1 := by rw [hq']; field_simp
  have q8 : q ≤ 1 / 8 := by rw [hq']; exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) μ8
  obtain ⟨p1, p2, p3⟩ := psi_steep hq q0 q8 hw hl (by linarith) l4 st b0 hE hψ
  obtain ⟨r1, r2⟩ := sqrt3_bounds
  have hr := sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  obtain ⟨r, hrr⟩ : ∃ r, r = √3 := ⟨_, rfl⟩
  rw [← hrr] at st st2 r1 r2 hr ⊢
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = (u * μ - r * (w * μ)) / 2 := ⟨_, rfl⟩
  have σ0 : 0 ≤ σ := by
    have := mul_le_mul_of_nonneg_right st μ0.le
    rw [hσ]; linarith
  have σ1 : σ ≤ 1 := by rw [hσ]; linarith
  obtain ⟨s, hs⟩ : ∃ s, s = σ * q := ⟨_, rfl⟩
  have s1 : s = (u - r * w) / 2 := by rw [hs, hσ]; linear_combination ((u - r * w) / 2) * hq
  have s0 : 0 ≤ s := by rw [hs]; exact mul_nonneg σ0 q0.le
  have s8 : s ≤ 1 / 8 := le_trans (by rw [hs]; exact mul_le_of_le_one_left q0.le σ1) q8
  obtain ⟨k, k0, k2, lk, hw', hu', hl'⟩ := st_coord r1.le hr hw hl l2 l4 st s1 s8
  obtain ⟨w1, uw1⟩ := st_uw r1.le r2.le hr s0 s8 k0 hw' hu'
  obtain ⟨D0, D1⟩ := st_tilt (w := w) r2.le q0 q8 hq μ0 σ0 σ1 hs k0 k2 l2 lk w1
  have eD : 4 * (w * μ) - r * (l ^ 2 / 2 - (u * μ - r * (w * μ))) = μ * (4 * w - r * q * (l ^ 2 / 2 - 2 * σ)) := by
    rw [hσ]; linear_combination (r * (l ^ 2 / 2 - (u * μ - r * (w * μ)))) * hq
  have eN : l * (l ^ 2 + 2 * (u * μ - r * (w * μ))) = l * (l ^ 2 + 4 * σ) := by rw [hσ]; ring
  rw [eD, eN]
  refine ⟨D0, ?_⟩
  obtain ⟨L1, L2⟩ := st_gain r1.le r2.le hr q0 s0 s8 k0 l2 lk hw hw' hu' hl' rfl rfl
  have ss : s ^ 2 ≤ 1 / 8 * s := by rw [sq]; exact mul_le_mul_of_nonneg_right s8 s0
  have u1 : 1.72 ≤ u := by
    rw [hu']
    have := mul_le_mul r1.le (by linarith : 1.996 ≤ 2 - 0.251 * s ^ 2 + k) (by norm_num) (by linarith)
    linarith
  have bμ : μ + 0.86 ≤ b := by
    apply le_of_sq_le_sq _ b0.le
    have h1 : 1.72 * μ ≤ u * μ := mul_le_mul_of_nonneg_right u1 μ0.le
    have h2 : 2 ^ 2 ≤ l ^ 2 := pow_le_pow_left₀ (by norm_num) l2 2
    have e : (μ + 0.86) ^ 2 = μ ^ 2 + 1.72 * μ + 0.7396 := by ring
    rw [e]; linarith
  have Y0 : 0 ≤ b ^ 2 * ψ - w * μ := by
    refine le_trans ?_ p2
    have h1 : 0 ≤ w * (l ^ 2 / 2 - w ^ 2 / 3) := mul_nonneg hw.le (by linarith [sq_nonneg w, sq_nonneg u])
    have h2 : 0 ≤ q * (w * l ^ 2 / 2 - w ^ 3 / 3) := mul_nonneg q0.le (by linarith)
    have u0 : 0 < u := by linarith
    have h3 : 0 ≤ q ^ 2 * (w * u * l ^ 2 / 6) := by positivity
    have h4 : 0 < u * w := by positivity
    linarith
  have cur := area_cost (q := q) (c := 4.61) hb Y0 (by
    have h2 : q * (μ - 0.14) ≤ q * (b - 1) := mul_le_mul_of_nonneg_left (by linarith) q0.le
    linarith)
  have z1 : r / 2 * (w * (1 + u * q / 2 + l ^ 2 * q ^ 2 / 6)) - r - t l ≤ r / 2 * (b * ψ) - r - t l := by
    linarith [mul_le_mul_of_nonneg_left p3 (by linarith : 0 ≤ r / 2)]
  have z3 : 5.265 * (w * q) ≤ 10 * J * ψ := mul_le_mul (by linarith) p1 (by positivity) (by linarith)
  have F := st_sum P1 q0 q8 σ0 σ1 hs k0 w1 p2 L1 L2 D1 z3
  have z2 := mul_le_mul_of_nonneg_left z1 (by linarith : 0 ≤ 2 * π * K)
  linarith only [F, cur, z2]

/-- A straight wall. -/
lemma flat_wall {w u l : ℝ} (hw : 0 < w) (u0 : 0 ≤ u) (hl : w ^ 2 + u ^ 2 = l ^ 2) (l2 : 2 ≤ l) (st : u ≤ √3 * w) :
    4 * l * d6 (arctan (u / w)) ≤ 2 * π * K * (w * (u + √3) / 2 - √3 - t l) := by
  have hp := pi_pos
  have l0 : 0 < l := by linarith
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = arctan (u / w) := ⟨_, rfl⟩
  have τ0 : 0 ≤ τ := by rw [hτ, ← arctan_zero]; exact arctan_strictMono.monotone (by positivity)
  have τ1 : τ ≤ π / 3 := by
    rw [hτ, ← arctan_sqrt_three]; exact arctan_strictMono.monotone ((div_le_iff₀ hw).2 st)
  have sq1 : √(1 + (u / w) ^ 2) = l / w := by
    rw [sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
    field_simp; linarith
  have cτ : l * cos τ = w := by rw [hτ, cos_arctan, sq1]; field_simp
  have sτ : l * sin τ = u := by rw [hτ, sin_arctan, sq1]; field_simp
  have W := wall_inequality l2 τ0 τ1
  rw [cτ, sτ] at W
  have h1 := mul_le_mul_of_nonneg_left W (by linarith : 0 ≤ 2 * π)
  have h2 : 2 * π * (2 / π * l * min τ (π / 3 - τ)) = 4 * l * min τ (π / 3 - τ) := by field_simp; ring
  have h3 : d6 τ = min τ (π / 3 - τ) := by
    rw [d6_of_abs (by rw [abs_of_nonneg τ0]; exact τ1), abs_of_nonneg τ0]
  rw [h2] at h1
  rw [← hτ, h3]; unfold t; linarith only [h1]

/-- The sum, with `m = w q`, `A` the area less that at a straight wall and `B = b ψ - w`. -/
lemma flat_sum {P q l u m A B : ℝ} (P1 : 15.63 ≤ P) (P2 : P ≤ 15.64) (q0 : 0 < q) (q8 : q ≤ 1 / 8) (u0 : 0 ≤ u)
    (m0 : 0 < m) (hA : 0.0625 * l ^ 2 * m ≤ A) (hB : m * (0.38 * u - 0.145 * (l ^ 2 * q)) ≤ B) :
    1.5625 * l * m + 5.03 * q * (A / 2) + 2.515 * (u * m) ≤ P * (A / 2) + P * √3 / 2 * B + 5.05 * m := by
  obtain ⟨r1, r2⟩ := sqrt3_bounds
  have z1 : 7.5 * (0.0625 * l ^ 2 * m) ≤ (P / 2 - 2.515 * q) * A :=
    mul_le_mul (by linarith) hA (by positivity) (by linarith)
  have r3 : 13.53 ≤ P * √3 / 2 := by
    have := mul_le_mul P1 r1.le (by norm_num) (by linarith)
    linarith
  have r4 : P * √3 / 2 ≤ 13.55 := by
    have := mul_le_mul P2 r2.le (by positivity) (by norm_num)
    linarith
  obtain ⟨R, hR⟩ : ∃ R, R = P * √3 / 2 := ⟨_, rfl⟩
  rw [← hR] at r3 r4 ⊢
  have h1 := mul_le_mul_of_nonneg_left hB (by linarith : 0 ≤ R)
  have h2 : 13.53 * (0.38 * (u * m)) ≤ R * (0.38 * (u * m)) := mul_le_mul_of_nonneg_right r3 (by positivity)
  have h3 : R * (0.145 * (l ^ 2 * q * m)) ≤ 13.55 * (0.145 * (l ^ 2 * q * m)) :=
    mul_le_mul_of_nonneg_right r4 (by positivity)
  have z4 : l ^ 2 * q * m ≤ l ^ 2 * (1 / 8) * m :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left q8 (sq_nonneg l)) m0.le
  have z5 : 0 ≤ m * (0.22 * l ^ 2 - 1.5625 * l + 5.05) := mul_nonneg m0.le (by nlinarith [sq_nonneg (l - 3.55)])
  have z7 : 0 ≤ u * m := by positivity
  have z8 : 0 ≤ l ^ 2 * m := by positivity
  linarith only [z1, h1, h2, h3, z4, z5, z7, z8]

/-- The cost of a leaf tilted by at most 60 degrees. -/
theorem flat_num {w u μ l b ψ : ℝ} (hb : 10 ≤ b) (μ8 : 8 ≤ μ) (μb : μ ≤ b) (hw : 0 < w) (u0 : 0 ≤ u)
    (hl : w ^ 2 + u ^ 2 = l ^ 2) (l2 : 2 ≤ l) (l4 : l < 4) (st : u ≤ √3 * w)
    (hE : μ ^ 2 + u * μ + l ^ 2 / 4 ≤ b ^ 2) (hψ : ψ = arctan (w * μ / (μ ^ 2 - l ^ 2 / 4))) :
    4 * l * d6 (arctan (u / w)) + l * (w * μ) / (b - 2) ^ 2 + (J + 4) * ((b ^ 2 * ψ - w * μ) / (2 * (b - 1))) ≤
      2 * π * K * ((b ^ 2 * ψ - w * μ) / 2 + √3 / 2 * (b * ψ) - √3 - t l) + 10 * J * ψ := by
  obtain ⟨J1, -, P1, P2⟩ := consts
  have μ0 : 0 < μ := by linarith
  have b0 : 0 < b := by linarith
  have l0 : 0 < l := by linarith
  obtain ⟨q, hq'⟩ : ∃ q, q = 1 / μ := ⟨_, rfl⟩
  have q0 : 0 < q := by rw [hq']; positivity
  have hq : q * μ = 1 := by rw [hq']; field_simp
  have q8 : q ≤ 1 / 8 := by rw [hq']; exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) μ8
  obtain ⟨p1, p2, p3⟩ := psi_flat hq q0 q8 hw u0 hl l0 l4 st b0 hE hψ
  have W := flat_wall hw u0 hl l2 st
  obtain ⟨m, hm⟩ : ∃ m, m = w * q := ⟨_, rfl⟩
  rw [← hm] at p1 p2 p3
  have m0 : 0 < m := by rw [hm]; positivity
  -- the change of the tilt along the leaf
  have c1 : l * (w * μ) / (b - 2) ^ 2 ≤ 1.5625 * l * m := by
    rw [div_le_iff₀ (pow_pos (by linarith) 2)]
    have h1 : μ ^ 2 ≤ (1.25 * (b - 2)) ^ 2 := pow_le_pow_left₀ μ0.le (by linarith) 2
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_pos l0 m0).le
    have e : l * m * μ ^ 2 = l * (w * μ) := by rw [hm]; linear_combination (l * w * μ) * hq
    rw [e] at h2; linarith only [h2]
  have Y0 : 0 ≤ b ^ 2 * ψ - w * μ := le_trans (by positivity) p2
  have cur := area_cost (q := q) (c := 5.03) hb Y0 (by
    have h2 : q * (0.9 * μ) ≤ q * (b - 1) := mul_le_mul_of_nonneg_left (by linarith) q0.le
    linarith)
  have z2 : 5.05 * m ≤ 10 * J * ψ := by
    have := mul_le_mul (by linarith : 5.265 ≤ 10 * J) p1 (by positivity) (by linarith)
    linarith
  have F := flat_sum (l := l) P1 P2 q0 q8 u0 m0 (A := b ^ 2 * ψ - w * μ - u * w) (B := b * ψ - w) (by linarith) (by linarith)
  have z6 : 5.03 * q * (u * w / 2) = 2.515 * (u * m) := by rw [hm]; ring
  linarith only [F, W, c1, cur, z2, z6]

end CirclePacking.Turning
