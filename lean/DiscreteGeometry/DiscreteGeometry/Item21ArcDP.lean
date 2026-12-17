import Mathlib

namespace DiscreteGeometry.ArcDP

def wedge (x y u v : ℝ) := x*v-y*u

theorem splice (x y u v a b : ℝ) :
    wedge x y (u-x) (v-y)+wedge (u-x) (v-y) (a-u) (b-v) =
    2*wedge x y u v + wedge (u-x) (v-y) a b := by
  unfold wedge
  ring

theorem hinge (x y u v : ℝ) (hx : x ≤ y) (hu : u ≤ v) :
    max (x-u) 0 + max (y-v) 0 ≤ max (x-v) 0 + max (y-u) 0 := by
  rcases le_total x u with h|h
  · rw [max_eq_right (by linarith : x-u ≤ 0), zero_add]
    exact le_add_of_nonneg_of_le (le_max_right _ _) (max_le_max (by linarith) le_rfl)
  rcases le_total y v with g|g
  · rw [max_eq_right (by linarith : y-v ≤ 0), add_zero]
    exact le_add_of_nonneg_of_le (le_max_right _ _) (max_le_max (by linarith) le_rfl)
  rw [max_eq_left (by linarith : 0 ≤ x-u), max_eq_left (by linarith : 0 ≤ y-v)]
  linarith [le_max_left (x-v) 0, le_max_left (y-u) 0]

theorem hinge_move (x : ℝ) : 0 ≤ max (x+1) 0 - max x 0 ∧
    max (x+1) 0 - max x 0 ≤ 1 := by
  constructor
  · exact sub_nonneg.mpr (max_le_max (by linarith) le_rfl)
  · rw [sub_le_iff_le_add]
    exact max_le (by linarith [le_max_left x 0]) (by linarith [le_max_right x 0])

theorem close (x y a b : ℝ) (h : 2 ≤ x-y) (hab : a-b ≤ 0.1)
    (hx : 2*(x-a)-1 ≤ 0.31) (hy : 2*(b-y)-1 ≤ 0.31) : False := by
  linarith

theorem determinant_bound (a b e c : ℝ) (hc : 0 < c)
    (h : -(2*e) ≤ c*(2*a+b)) (hb : b ≤ 2*e/c) : -2*e/c ≤ a := by
  rw [le_div_iff₀ hc] at hb
  rw [div_le_iff₀ hc]
  linarith

theorem abel (s u : ℕ → ℝ) (n : ℕ) (h : s 0 = 0) :
    (∑ i ∈ Finset.range n, (s (i+1)-s i)*u i) =
      s n*u n + ∑ i ∈ Finset.range n, s (i+1)*(u i-u (i+1)) := by
  induction n with
  | zero => simp [h]
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    ring

theorem first_odd (x y u v : ℝ) (hx : 0.9 ≤ x) (hy : |y| ≤ 0.1)
    (hv : v < 0) (hu : |u| ≤ -v/10) : wedge x y u v ≤ 0.8*v := by
  have hh : |y*u| ≤ 0.1*(-v/10) := by
    rw [abs_mul]
    exact mul_le_mul hy hu (abs_nonneg _) (by norm_num)
  unfold wedge
  nlinarith [(abs_le.mp hh).1, mul_le_mul_of_nonpos_right hx hv.le]

theorem opposite (a b c d : ℝ) :
    wedge a b (-c) (-d) = -wedge a b c d := by
  unfold wedge
  ring

theorem down_pair (a b t : ℝ) :
    wedge (Real.cos a-Real.cos (a+t)) (Real.sin a-Real.sin (a+t))
      (Real.cos b-Real.cos (b+t)) (Real.sin b-Real.sin (b+t)) =
    2*(1-Real.cos t)*Real.sin (b-a) := by
  unfold wedge
  rw [Real.cos_add, Real.cos_add, Real.sin_add, Real.sin_add, Real.sin_sub]
  linear_combination (Real.cos a * Real.sin b - Real.sin a * Real.cos b) *
    Real.sin_sq_add_cos_sq t

end DiscreteGeometry.ArcDP
