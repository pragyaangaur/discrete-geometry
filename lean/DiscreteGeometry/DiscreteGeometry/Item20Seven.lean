import Mathlib

/-! Scalar and contraction estimates for the seven-step spatial bound. -/
namespace DiscreteGeometry.Seven
open Finset Real
variable {ι : Type*} [Fintype ι]

/-- Both orders of a pair are counted. -/
lemma bivector (v w : ι → ℝ) (hv : ∑ i, v i^2 = 1) (hw : ∑ i, w i^2 = 1)
    (ho : ∑ i, v i*w i = 0) :
    ∑ i, ∑ j, (v i * w j - v j * w i)^2 = 2 := by
  have h (i : ι) : ∑ j, (v i * w j - v j * w i)^2 = v i^2 + w i^2 := by
    calc
      _ = ∑ j, (v i^2 * w j^2 + w i^2 * v j^2 - 2*v i*w i*(v j*w j)) := by
        apply sum_congr rfl
        intro j _
        ring
      _ = _ := by rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
        hw, hv, ho]; ring
  simp_rw [h]
  rw [sum_add_distrib, hv, hw]
  norm_num

/-- Evaluation of a contracted alternating form on a unit two-frame. -/
theorem contraction (a : ι → ι → ℝ) (v w : ι → ℝ)
    (ha : ∀ i j, a i j = -a j i)
    (hv : ∑ i, v i^2 = 1) (hw : ∑ i, w i^2 = 1) (ho : ∑ i, v i*w i = 0) :
    2 * (∑ i, ∑ j, a i j * v i * w j)^2 ≤ ∑ i, ∑ j, a i j ^ 2 := by
  have h := sum_mul_sq_le_sq_mul_sq (univ : Finset (ι × ι))
    (fun p => a p.1 p.2) (fun p => v p.1 * w p.2 - v p.2 * w p.1)
  simp only [Fintype.sum_prod_type] at h
  rw [bivector v w hv hw ho] at h
  have e : (∑ i, ∑ j, a i j * (v i * w j - v j * w i)) =
      2 * (∑ i, ∑ j, a i j * v i * w j) := by
    simp only [mul_sub, sum_sub_distrib, ← mul_assoc]
    conv_lhs => rhs; rw [sum_comm]
    rw [two_mul, sub_eq_add_neg, ← sum_neg_distrib]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro j _
    rw [ha j i]
    ring
  rw [e] at h
  nlinarith

lemma mixed_loss (p q p' q' : ℕ) (hp : p ≤ p') (hq : q ≤ q') :
    min p q ≤ min p' q' ∧ max p' q' + min p q ≤ p' + q' := by omega

lemma seven_sine (t : ℝ) :
    sin (7*t) = sin t * (7*cos t^6 - 35*cos t^4*sin t^2 +
      21*cos t^2*sin t^4 - sin t^6) := by
  rw [show 7*t = t + (t + (t + (t + (t + (t+t))))) by ring]
  simp only [sin_add, cos_add]
  ring

lemma root_gap (x : ℝ) (hx : 1 ≤ x)
    (h : 7*x^3 - 35*x^2 + 21*x - 1 = 0) : 30 < 7*x := by
  by_contra! hi
  have hq : 0 < 7*x^2 - 5*x - 3/7 := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hi) hq.le]

theorem heptagon_gap : 30 < 7 * cot (π/7)^2 := by
  let t := π/7
  have ht : 0 < t := by unfold t; positivity
  have hu : t < π/4 := by unfold t; linarith [pi_pos]
  have hs : 0 < sin t := sin_pos_of_pos_of_lt_pi ht (by linarith [pi_pos])
  have hc : 0 < cos t := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have he := seven_sine t
  rw [show 7*t = π by unfold t; ring, sin_pi] at he
  have hz := (mul_eq_zero.mp he.symm).resolve_left hs.ne'
  have hle : sin t ≤ cos t := by
    have H := sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ π/4 - t by linarith)
      (by linarith [pi_pos])
    rw [sin_sub, sin_pi_div_four, cos_pi_div_four] at H
    nlinarith [show 0 < Real.sqrt 2 by positivity]
  rw [cot_eq_cos_div_sin]
  apply root_gap
  · have : 1 ≤ cos t / sin t := (one_le_div hs).mpr hle
    nlinarith
  · change 7*((cos t / sin t)^2)^3 - 35*((cos t / sin t)^2)^2 +
        21*(cos t / sin t)^2 - 1 = 0
    field_simp
    linarith

end DiscreteGeometry.Seven
