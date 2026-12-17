import Mathlib

namespace DiscreteGeometry.OddSize
open Real Finset

/-- The exceptional chord is steeper to the left, flatter to the right. -/
theorem exceptional (a t : ℝ) (hc : 0 < cos t) (hs : 0 < sin t)
    (ha : 0 < sin a) :
    sin t / cos t * cos (a+t) < sin t * cos a ∧
      sin t * cos a < sin t / cos t * cos (a-t) := by
  have h := mul_pos ha (sq_pos_of_pos hs)
  rw [cos_add,cos_sub]
  constructor
  · rw [div_mul_eq_mul_div, div_lt_iff₀ hc]
    linarith
  · rw [div_mul_eq_mul_div, lt_div_iff₀ hc]
    linarith

theorem zero_gap (a t : ℝ) (hc : 0 < cos t) (hs : 0 < sin t)
    (hl : 0 < sin (a-t)) (hr : 0 < sin (a+t)) :
    sin t * cos (a+t) < sin t / cos t * cos a ∧
    sin t / cos t * cos a < sin t * cos (a-t) := by
  rw [div_mul_eq_mul_div]
  have h1 : cos a - cos (a+t)*cos t = sin t * sin (a+t) := by
    rw [cos_add,sin_add]
    linear_combination -cos a * sin_sq_add_cos_sq t
  have h2 : cos (a-t)*cos t - cos a = sin t * sin (a-t) := by
    rw [cos_sub,sin_sub]
    linear_combination cos a * sin_sq_add_cos_sq t
  constructor
  · apply (lt_div_iff₀ hc).mpr
    have h := mul_pos hs hr
    rw [← h1] at h
    linarith [mul_pos hs h]
  · apply (div_lt_iff₀ hc).mpr
    have h := mul_pos hs hl
    rw [← h2] at h
    linarith [mul_pos hs h]

theorem chord (a t : ℝ) :
    sin (a+t)-sin (a-t)=2*sin t*cos a := by rw [sin_add,sin_sub];ring

theorem lattice_pair (u v x : ℤ) (n : ℤ) (hn : 0 < n)
    (hu : -n ≤ u ∧ u ≤ n) (hv : -n ≤ v ∧ v ≤ n)
    (hx : 0 < x ∧ x < 2*n) (he : ∃ k : ℤ, v-u=x+2*n*k) :
    v-u=x ∨ v-u=x-2*n := by
  obtain ⟨k,hk⟩ := he
  have h1 : k ≤ 0 := by
    by_contra! h
    nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ k by omega) hn.le]
  have h2 : -1 ≤ k := by
    by_contra! h
    nlinarith [mul_le_mul_of_nonneg_left (show k ≤ -2 by omega) hn.le]
  rcases (show k=0 ∨ k= -1 by omega) with e|e <;> subst k <;> simp_all <;> omega

theorem cyclic_zero {ι : Type*} [Fintype ι] (p : Equiv.Perm ι) (q : ι → ℝ) :
    ∑ i, (q (p i)-q i)=0 := by
  rw [sum_sub_distrib, Equiv.sum_comp p, sub_self]

theorem support_optimum {ι : Type*} [Fintype ι] (p : Equiv.Perm ι)
    (x y A B : ι → ℝ) (m : ℝ)
    (h : ∀ i, A i-m*(x (p i)-x i) ≤ B i-m*(y (p i)-y i)) :
    (∑ i, A i) ≤ ∑ i, B i := by
  have hs := sum_le_sum (s := univ) (fun i _ => h i)
  rw [sum_sub_distrib,sum_sub_distrib,←mul_sum,←mul_sum,
    cyclic_zero,cyclic_zero,mul_zero,sub_zero,sub_zero] at hs
  exact hs

end DiscreteGeometry.OddSize
