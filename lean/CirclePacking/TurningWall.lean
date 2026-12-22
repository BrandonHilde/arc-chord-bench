import CirclePacking.Turning
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Empty disks and edges at the wall (sections 1 to 3 and 5 of `turning/PROOF.md`)

`X` is a set of points in the disk of radius `b` to which no point can be added: every point of the disk
is closer than 2 to a point of `X`.

* `empty_disk`: a disk of radius `R ≥ 2` without points of `X` has its centre farther than `b + R - 2`
  from the middle;
* `cos_ge`: the points of the big disk on its rim lie within `arccos (1 - 2/R)` of the direction to the middle;
* `chord_tilt`: a chord of length at least 2 between two such points is tilted by at most 60 degrees;
* `inner_side`: and the middle is on its inner side;
* `wall_edge`: the area wasted between a chord and the round wall pays for its tilt (section 5).
-/

namespace CirclePacking.Turning

open Real

section Space

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem empty_disk {X : Set V} {b R : ℝ} {c : V} (hb : 0 < b) (hR : 2 ≤ R)
    (sat : ∀ z : V, ‖z‖ ≤ b → ∃ x ∈ X, dist x z < 2) (emp : ∀ x ∈ X, R ≤ dist x c) :
    b + R - 2 < ‖c‖ := by
  rcases le_or_gt ‖c‖ b with h | h
  · obtain ⟨x, hx, h1⟩ := sat c h
    linarith [emp x hx]
  · have hc : 0 < ‖c‖ := hb.trans h
    obtain ⟨x, hx, h1⟩ := sat ((b / ‖c‖) • c) (by
      rw [norm_smul, norm_div, norm_norm, norm_of_nonneg hb.le, div_mul_cancel₀ _ hc.ne'])
    have h2 : dist ((b / ‖c‖) • c) c = ‖c‖ - b := by
      have e : (b / ‖c‖) • c - c = (-((‖c‖ - b) / ‖c‖)) • c := by
        rw [show (b / ‖c‖) • c - c = (b / ‖c‖ - 1) • c by rw [sub_smul, one_smul]]
        congr 1; field_simp; ring
      rw [dist_eq_norm, e, norm_smul, norm_neg, norm_div, norm_norm,
        norm_of_nonneg (by linarith : 0 ≤ ‖c‖ - b), div_mul_cancel₀ _ hc.ne']
    linarith [emp x hx, dist_triangle x ((b / ‖c‖) • c) c]

/-- `p` in the big disk, on the rim of a disk of radius `R` about `c`: the cosine of the angle at `c` between
the middle and `p` is at least `1 - 2/R` (here multiplied by `‖c‖ R`). -/
theorem cos_ge {b R : ℝ} {c p : V} (hb : 0 ≤ b) (hR : 2 ≤ R) (hc : b + R - 2 < ‖c‖) (hp : ‖p‖ ≤ b)
    (hpc : ‖p - c‖ = R) : (R - 2) * ‖c‖ ≤ inner ℝ (-c) (p - c) := by
  have h := norm_add_sq_real (p - c) c
  rw [sub_add_cancel, hpc] at h
  have e : inner ℝ (-c) (p - c) = -inner ℝ (p - c) c := by rw [inner_neg_left, real_inner_comm]
  have h1 : ‖p‖ ^ 2 ≤ b ^ 2 := by gcongr
  rw [e]
  nlinarith [norm_nonneg p]

/-- Such points lie in a cap at the wall. -/
theorem in_cap {R : ℝ} {c p : V} (hpc : ‖p - c‖ ≤ R) : (‖c‖ - R) * ‖c‖ ≤ inner ℝ p c := by
  have h := real_inner_le_norm (c - p) c
  rw [inner_sub_left, real_inner_self_eq_norm_sq, norm_sub_rev] at h
  nlinarith [norm_nonneg c]

end Space

/-- Section 3(a). Two points of a circle of radius `R ≥ 2` at angles `x, y` from the direction to the middle,
both with cosine at least `1 - 2/R`, at distance `2 R sin (|x - y|/2) ≥ 2`: their chord is tilted by
`|x + y|/2 ≤ 60°`. -/
theorem chord_tilt {R x y : ℝ} (hR : 2 ≤ R) (hx : |x| ≤ π) (hy : |y| ≤ π) (cx : 1 - 2 / R ≤ cos x)
    (cy : 1 - 2 / R ≤ cos y) (hs : 1 / R ≤ sin (|x - y| / 2)) : |x + y| / 2 ≤ π / 3 := by
  have hR0 : 0 < R := by linarith
  have key := tilt_le (v := 1 / R) (by positivity) (by rw [div_le_div_iff₀ hR0 (by norm_num)]; linarith)
  rw [show 2 * (1 / R) = 2 / R by ring] at key
  have b1 : ∀ z : ℝ, |z| ≤ π → 1 - 2 / R ≤ cos z → |z| ≤ arccos (1 - 2 / R) := by
    intro z hz hc
    rw [← arccos_cos (abs_nonneg z) hz, cos_abs]
    exact arccos_le_arccos hc
  have b2 : arcsin (1 / R) ≤ |x - y| / 2 := by
    have h0 : 0 ≤ |x - y| / 2 := by positivity
    rcases le_total (|x - y| / 2) (π / 2) with h | h
    · rw [← arcsin_sin (by linarith [pi_pos]) h]; exact monotone_arcsin hs
    · exact (arcsin_le_pi_div_two _).trans h
  have h1 := b1 x hx cx
  have h2 := b1 y hy cy
  have b3 : |x + y| / 2 + |x - y| / 2 ≤ arccos (1 - 2 / R) := by
    rcases abs_cases x with ⟨e1, _⟩ | ⟨e1, _⟩ <;> rcases abs_cases y with ⟨e2, _⟩ | ⟨e2, _⟩ <;>
      rcases abs_cases (x + y) with ⟨e3, _⟩ | ⟨e3, _⟩ <;>
      rcases abs_cases (x - y) with ⟨e4, _⟩ | ⟨e4, _⟩ <;> linarith
  linarith

/-- Section 3(b), for `b ≥ 8`: the middle is on the inner side of the chord. Here `C` is the distance from the
middle to the centre of the empty disk. -/
theorem inner_side {b C R x y : ℝ} (hb : 8 ≤ b) (hR : 2 ≤ R) (hC : b + R - 2 < C) (hx : |x| ≤ π)
    (hy : |y| ≤ π) (cx : 1 - 2 / R ≤ cos x) (cy : 1 - 2 / R ≤ cos y)
    (hs : 1 / R ≤ sin (|x - y| / 2)) : R * cos ((x - y) / 2) < C * cos ((x + y) / 2) := by
  have hR0 : 0 < R := by linarith
  have hp := pi_pos
  have T := chord_tilt hR hx hy cx cy hs
  have e : |(x + y) / 2| = |x + y| / 2 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have u : R * cos ((x - y) / 2) ≤ R * 1 := mul_le_mul_of_nonneg_left (cos_le_one _) hR0.le
  rcases lt_or_ge R 3 with h | h
  · have c1 : 1 / 2 ≤ cos ((x + y) / 2) := by
      rw [← cos_abs, e, ← cos_pi_div_three]
      exact cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) T
    nlinarith
  · have c1 : 1 - 2 / R ≤ cos ((x + y) / 2) := by
      have m : |(x + y) / 2| ≤ max |x| |y| := by
        rw [e]; linarith [abs_add_le x y, le_max_left |x| |y|, le_max_right |x| |y|]
      rw [← cos_abs ((x + y) / 2)]
      rcases max_cases |x| |y| with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] at m
      · rw [← cos_abs x] at cx
        exact cx.trans (cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hx m)
      · rw [← cos_abs y] at cy
        exact cy.trans (cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hy m)
    have r0 : 2 / R ≤ 2 / 3 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h
    have r1 : 2 / R * R = 2 := by field_simp
    have h1 : C * (1 - 2 / R) ≤ C * cos ((x + y) / 2) := mul_le_mul_of_nonneg_left c1 (by linarith)
    have h2 : (b + R - 2) * (1 - 2 / R) < C * (1 - 2 / R) :=
      mul_lt_mul_of_pos_right hC (by linarith)
    have h3 : (b - 2) * (2 / R) ≤ (b - 2) * (2 / 3) := mul_le_mul_of_nonneg_left r0 (by linarith)
    nlinarith

/-! ### Section 5: the area between an edge and the round wall -/

lemma arctan_ge {z : ℝ} (hz : 0 ≤ z) : z - z ^ 3 / 3 ≤ arctan z := by
  have hd : ∀ x : ℝ, HasDerivAt (fun x => arctan x - (x - x ^ 3 / 3)) (x ^ 4 / (1 + x ^ 2)) x := by
    intro x
    have h := (hasDerivAt_arctan x).sub ((hasDerivAt_id x).sub (((hasDerivAt_id x).pow 3).div_const 3))
    refine h.congr_deriv ?_
    have : 1 + x ^ 2 ≠ 0 := by positivity
    simp only [id]; field_simp; ring
  have hm : Monotone fun x : ℝ => arctan x - (x - x ^ 3 / 3) :=
    monotone_of_deriv_nonneg (fun x => (hd x).differentiableAt)
      (fun x => by rw [(hd x).deriv]; positivity)
  have := hm hz
  simp only [arctan_zero] at this
  linarith

/-- One half of an edge: `w` is its width along the wall and `p` the depth of its end. -/
lemma half_edge {b w p : ℝ} (hb : 30 ≤ b) (w0 : 0 ≤ w) (w4 : w ≤ 4) (p0 : 0 ≤ p) (p3 : p ≤ 3) :
    w / 2 * (b + p) - 3.67 / b ≤ b ^ 2 * arctan (w / 2 / (b - p)) ∧
      w / 2 - 0.123 / b ≤ b * arctan (w / 2 / (b - p)) := by
  have hb0 : 0 < b := by linarith
  have hbp : 0 < b - p := by linarith
  obtain ⟨z, hz⟩ : ∃ z, z = w / 2 / (b - p) := ⟨_, rfl⟩
  have z0 : 0 ≤ z := by rw [hz]; positivity
  have e : (b - p) * z = w / 2 := by rw [hz]; field_simp
  have h1 : b * z ≤ 2.2223 := by nlinarith
  have h0 : 0 ≤ b * z := by positivity
  have h2 : (b * z) ^ 3 ≤ 2.2223 ^ 3 := by gcongr
  have h3 := arctan_ge z0
  have h4 : b ^ 2 * (z ^ 3 / 3) ≤ 3.67 / b := by
    rw [le_div_iff₀ hb0]; nlinarith
  have h5 : b * (z ^ 3 / 3) ≤ 0.123 / b := by
    rw [le_div_iff₀ hb0]
    have h6 : b * (z ^ 3 / 3) * b * b ≤ 3.67 := by nlinarith
    have h7 : 0 ≤ b * (z ^ 3 / 3) * b := by positivity
    nlinarith
  rw [← hz]
  constructor
  · have h8 : w / 2 * (b + p) ≤ b ^ 2 * z := by rw [← e]; nlinarith [mul_nonneg z0 (sq_nonneg p)]
    have h9 := mul_le_mul_of_nonneg_left h3 (sq_nonneg b)
    linarith
  · have h8 : w / 2 ≤ b * z := by rw [← e]; nlinarith
    have h9 := mul_le_mul_of_nonneg_left h3 hb0.le
    linarith

/-- Section 5. An edge of width `w` whose ends lie at depths `p` and `q` below the wall of a disk of radius
`b`, seen from the middle under the angle `ψ`. The waste between edge and wall is at least that at a
straight wall, less `4/b`. -/
theorem wall_waste {b w p q ψ : ℝ} (hb : 30 ≤ b) (w0 : 0 ≤ w) (w4 : w ≤ 4) (p0 : 0 ≤ p) (p3 : p ≤ 3)
    (q0 : 0 ≤ q) (q3 : q ≤ 3) (hψ : ψ = arctan (w / 2 / (b - p)) + arctan (w / 2 / (b - q))) :
    w * (p + q) / 2 + √3 / 2 * w - √3 - 4 / b ≤
      b ^ 2 * ψ / 2 - (b * w - w / 2 * (p + q)) / 2 + √3 / 2 * (b * ψ) - √3 := by
  obtain ⟨h1, h2⟩ := half_edge hb w0 w4 p0 p3
  obtain ⟨h3, h4⟩ := half_edge hb w0 w4 q0 q3
  obtain ⟨_, r2⟩ := sqrt3_bounds
  have hb0 : 0 < b := by linarith
  have h5 : w - 0.246 / b ≤ b * ψ := by
    rw [hψ]; have : (0.246 : ℝ) / b = 0.123 / b + 0.123 / b := by ring
    linarith
  have h6 : √3 / 2 * (w - 0.246 / b) ≤ √3 / 2 * (b * ψ) := mul_le_mul_of_nonneg_left h5 (by positivity)
  have h7 : √3 / 2 * (0.246 / b) ≤ 0.9 * (0.246 / b) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h8 : (4 : ℝ) / b = 3.67 / b + 0.9 * (0.246 / b) + 0.1086 / b := by ring
  have h9 : 0 ≤ 0.1086 / b := by positivity
  have h10 : b ^ 2 * ψ = b ^ 2 * arctan (w / 2 / (b - p)) + b ^ 2 * arctan (w / 2 / (b - q)) := by
    rw [hψ]; ring
  linarith

/-- The same for an edge of length `ℓ` and tilt `τ`, combined with `wall_inequality`: the waste at the round
wall pays for the misalignment and for the long edges, up to an error `4 K / b`. -/
theorem wall_edge {b ℓ τ p q ψ : ℝ} (hb : 30 ≤ b) (l2 : 2 ≤ ℓ) (l4 : ℓ ≤ 4) (t0 : 0 ≤ τ) (t1 : τ ≤ π / 3)
    (p0 : 0 ≤ p) (p3 : p ≤ 3) (q0 : 0 ≤ q) (q3 : q ≤ 3) (hpq : |p - q| = ℓ * sin τ)
    (hψ : ψ = arctan (ℓ * cos τ / 2 / (b - p)) + arctan (ℓ * cos τ / 2 / (b - q))) :
    2 / π * ℓ * min τ (π / 3 - τ) ≤
      K * ((b ^ 2 * ψ / 2 - (b * (ℓ * cos τ) - ℓ * cos τ / 2 * (p + q)) / 2 + √3 / 2 * (b * ψ) - √3) -
        min (1 / 2) (3 / 4 * max 0 (ℓ - 2 * √2)) + 4 / b) := by
  have hc : 0 ≤ cos τ := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have hw0 : 0 ≤ ℓ * cos τ := mul_nonneg (by linarith) hc
  have hw4 : ℓ * cos τ ≤ 4 := by nlinarith [cos_le_one τ]
  have h1 := wall_waste hb hw0 hw4 p0 p3 q0 q3 hψ
  have h2 : ℓ * sin τ ≤ p + q := by rw [← hpq, abs_le]; constructor <;> linarith
  have h3 := mul_le_mul_of_nonneg_left h2 hw0
  refine (wall_inequality l2 t0 t1).trans (mul_le_mul_of_nonneg_left ?_ (by unfold K; positivity))
  linarith

end CirclePacking.Turning
