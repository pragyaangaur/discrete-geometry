import Mathlib

namespace DiscreteGeometry.EqualTurns
open Real Finset

theorem half_chord (D t : ℝ) (hc : cos t ≠ 0) :
    cos (t/2) / cos t * (sin (D+t/2) - sin (D-t/2)) = tan t * cos D := by
  rw [sin_add, sin_sub, tan_eq_sin_div_cos]
  have hs : sin t = 2 * sin (t/2) * cos (t/2) := by
    convert sin_two_mul (t/2) using 2
    ring
  rw [hs]
  field_simp
  ring

theorem first_loss (T t w u v b : ℝ) (hp : 0 < T)
    (hc : |b-u| ≤ t^2/2) (hi : 3*t*w/4 ≤ u-v) :
    T*(3*t*w/4-t^2/2) ≤ T*(b-v) := by
  apply mul_le_mul_of_nonneg_left _ hp.le
  linarith [(abs_le.mp hc).1]

theorem two_steps (T t W n a b : ℝ) (hT : 0 < T) (ht : 0 < t)
    (hn : 0 < n) (hs : n*t < 1/20) (hw : 2 ≤ W*n)
    (ha : T*(-t^2/2) ≤ a) (hb : T*(3*t*W/4-t^2/2) ≤ b) :
    0 < a+b := by
  have hw' : t < W := by
    apply lt_of_mul_lt_mul_right _ hn.le
    linarith
  have hp : 0 < 3*W/4-t := by
    apply lt_of_mul_lt_mul_right _ hn.le
    linarith
  linarith [mul_pos (mul_pos hT ht) hp]

theorem aggregate {ι : Type*} [Fintype ι] (T t n : ℝ) (W cost : ι → ℝ)
    (hn : 0 < n) (ht : 0 < t) (htan : t ≤ T)
    (hsize : (Fintype.card ι : ℝ) ≤ n) (hs : n*t < 1/20)
    (hw : 4*n/7 ≤ ∑ i, W i)
    (hc : ∀ i, T*(3*t/(4*n)*W i-t^2/2) ≤ cost i) :
    t^2/3 < ∑ i, cost i := by
  have hT : 0 < T := ht.trans_le htan
  have h1 := sum_le_sum (s := univ) (fun i _ => hc i)
  rw [← mul_sum, sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul] at h1
  have h2 : 3*t/7 ≤ 3*t/(4*n) * ∑ i, W i := by
    calc
      _ = 3*t/(4*n)*(4*n/7) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hw (by positivity)
  have h3 : (Fintype.card ι : ℝ)*(t^2/2) < t/40 := by
    linarith [mul_lt_mul_of_pos_right hs ht, mul_le_mul_of_nonneg_right hsize (sq_nonneg t)]
  have h4 := mul_lt_mul_of_pos_left (show t/3 <
      3*t/(4*n)*(∑ i, W i)-(Fintype.card ι : ℝ)*(t^2/2) by linarith) hT
  linarith [mul_le_mul_of_nonneg_right htan ht.le]

end DiscreteGeometry.EqualTurns
