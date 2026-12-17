import Mathlib

namespace DiscreteGeometry.RankTwo
set_option autoImplicit false

theorem block_minors (U w b n c d a : ℝ) (h : U = a^2) :
    (U*b+2*U*c+d-(a*w+n)^2)/2 =
    U/2*(b-w^2)+U*c-a*w*n+(d-n^2)/2 := by
  rw [h]
  ring

theorem cancellation (a w n : ℝ) :
    -a^2*(-w/2)^2 - 2*a*(-w/2)*(-3*n/2) + (a*w+n)^2/4 =
    -a*w*n+n^2/4 := by ring

theorem spectral (U S x : ℝ) (hs : 6*S ≤ U) (hx : (U-S)/6-S/3 ≤ x) :
    U/12 ≤ x := by linarith

theorem absorption (n S U t : ℝ) (hs : 6*S ≤ U) (ht : 0 ≤ t)
    (hu : 0 ≤ U) (hn : (3*n/2)^2 ≤ S*t) : n^2/4 ≤ U/12*t := by
  nlinarith only [hn, mul_le_mul_of_nonneg_right hs ht, mul_nonneg hu ht]

theorem norm_bound (U S p t : ℝ) (hs : 6*S ≤ U) (hn : 0 ≤ S)
    (hp : p^2 ≤ U*S) (ht : t^2 ≤ 5*S^2/4) :
    2*(p+t)^2 ≤ U^2 := by
  have hu : 0 ≤ U := by linarith
  nlinarith only [hp, ht, sq_nonneg (p-t), mul_le_mul_of_nonneg_left hs hu,
    mul_le_mul_of_nonneg_right hs hn, sq_nonneg U]

theorem conclusion (d q t x y z k : ℝ)
    (hd : d-q/3+t^2/4 = x-y-z)
    (hx : x ≤ k) (hy : 0 ≤ y) (hz : -k ≤ z) :
    d ≤ q/3+2*k-t^2/4 := by linarith

end DiscreteGeometry.RankTwo
