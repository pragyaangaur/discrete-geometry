import Mathlib

namespace DiscreteGeometry.SimpleRemainder
set_option autoImplicit false

theorem scalar (a b p : ℝ) (h : a^2+b^2+p^2 ≤ 2/3) :
    (a*b+p)^2 ≤ a^2+b^2+p^2 := by
  have hi : a*b+2*p ≤ 2 := by
    linarith only [h, sq_nonneg (a-b), sq_nonneg (p-1),sq_nonneg a,sq_nonneg b,sq_nonneg p]
  have hj : -2 ≤ a*b+2*p := by
    linarith only [h, sq_nonneg (a+b), sq_nonneg (p+1),sq_nonneg a,sq_nonneg b,sq_nonneg p]
  rcases le_total 0 (a*b) with hpos | hneg
  · linarith only [mul_le_mul_of_nonneg_left hi hpos, sq_nonneg (a-b)]
  · linarith only [mul_le_mul_of_nonpos_left hj hneg, sq_nonneg (a+b)]

theorem low (P z : ℝ) :
    P^2 ≤ 2*P^2+2*P*z+3*z^2 := by
  linarith only [sq_nonneg (P+z), sq_nonneg z]

theorem high (L R T z v w u : ℝ) (h : z^2+v^2+w^2 ≤ 2/3) :
    u^2 ≤ 6*L^2+6*z*L*u+2*u^2+6*R^2+6*T^2-6*u*(v*R+w*T) := by
  linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg u),
    sq_nonneg (2*L+z*u),sq_nonneg (2*R-v*u),sq_nonneg (2*T-w*u)]

theorem join (k P u z l r : ℝ) (hl : P^2 ≤ l) (hr : u^2 ≤ r) :
    0 ≤ k^4*l+2*k^6*z*P*u+k^8*z^2*r := by
  linarith only [mul_le_mul_of_nonneg_left hl (show 0 ≤ k^4 by positivity),
    mul_le_mul_of_nonneg_left hr (show 0 ≤ k^8*z^2 by positivity),
    sq_nonneg (k^2*P+k^4*z*u)]

theorem radius (U N : ℝ) (h : 9*(N-U) ≤ 2*U) (hu : 0 ≤ U) :
    3*(N-U) ≤ 2*U := by linarith

end DiscreteGeometry.SimpleRemainder
