import Mathlib

namespace DiscreteGeometry.Steering

theorem ramp_gain (m n t : ℝ) (hm : 2 ≤ m) (hn : 0 < n)
    (ht : 0 < t) (hb : 6*n*t ≤ m) :
    1.75*n*t^2 < 0.098*m*(m^2-1)/n-m*n*t^2 := by
  have ha : 36*n^2*t^2 ≤ m^2 := by
    nlinarith [mul_pos hn ht]
  have he : 27*n^2*t^2 ≤ m^2-1 := by nlinarith
  rw [lt_sub_iff_add_lt, lt_div_iff₀ hn]
  have hf : 0 < n^2*t^2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left he (by linarith : 0 ≤ m),
    mul_le_mul_of_nonneg_right hm hf.le]

theorem opening (m n t : ℝ) (hm : 2 ≤ m) (hn : m ≤ n) :
    0.098*m*(m^2-1) - m*n^2*t^2 ≤
    0.84*m*(m^2-1)/6-m*(m-1)*n*t^2/2 -
      (m*(m^2-1)/24 + m*n^2*t^2/2) := by
  have he : 0 ≤ m*n*t^2 := by
    have : 0 < n := by linarith
    have : 0 < m := by linarith
    positivity
  nlinarith [mul_nonneg (show 0 ≤ m by linarith) (show 0 ≤ m^2-1 by nlinarith),
    mul_le_mul_of_nonneg_right hn he]

theorem variance (n S D E a b : ℝ) (hn : 0 ≤ n) (hs : 0.63*n ≤ S)
    (hd : 0.42*n ≤ D) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : S*a+D*b ≤ 2*E) : 0.63*n*a ≤ 2*E ∧ 0.42*n*b ≤ 2*E := by
  constructor <;> nlinarith [mul_nonneg hn ha, mul_nonneg hn hb, mul_le_mul_of_nonneg_right hs ha,
    mul_le_mul_of_nonneg_right hd hb]

theorem external (n t r : ℝ) (hn : 0 < n) (ht : t ≤ 0.00307)
    (hr : 0.63*n-12*n*t ≤ r) : 0.59*n ≤ r := by
  nlinarith [mul_le_mul_of_nonneg_left ht hn.le]

theorem transverse (x y s : ℝ) (hx : 0.63 ≤ x) (hy : 0.64 ≤ y)
    (hs : 0.7 ≤ s) : 0.09 < x*y*s-0.18 := by
  have hh : 0.63*0.64 ≤ x*y := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hs (show 0 ≤ x*y by linarith)]

theorem backward (u v a b t : ℝ) (hu : |u-a| ≤ t) (hv : |v-b| ≤ t)
    (ho : a ≤ b) : u-v ≤ 2*t ∧ (u-v=2*t → a=b ∧ u=a+t ∧ v=b-t) := by
  rw [abs_le] at hu hv
  exact ⟨by linarith, fun h => ⟨by linarith, by linarith, by linarith⟩⟩

theorem parity (u v : ℤ) (h : u-v ≤ 2) (hne : u-v ≠ 2) : u ≤ v+1 := by omega

theorem record (v r : ℤ) (hv : r ≤ v+1)
    (he : v ≤ r) : v=r ∨ v=r-1 := by omega

end DiscreteGeometry.Steering
