import Mathlib

namespace DiscreteGeometry.SecondCompound
set_option autoImplicit false

theorem mixed_bound (a b t : ℝ) (ha : a ≤ 6/5) (hb : b ≤ 1/5)
    (hb0 : 0 ≤ b) (ht : t^2 = a*b) : t ≤ 1/2 := by
  nlinarith [mul_le_mul_of_nonneg_right ha hb0]

theorem plane_square (m u v r : ℝ) (hm : 0 ≤ m) (hs : 2*m < 1)
    (hv : v^2 ≤ m*r) (hr : 0 ≤ r) :
    (1-2*m)*(u+v)^2 ≤ u^2+(1-2*m)*r/2 := by
  rcases hm.eq_or_lt with h|h
  · subst m
    have : v = 0 := by nlinarith
    subst v
    linarith
  apply le_of_mul_le_mul_left _ (show 0 < 2*m by linarith)
  nlinarith only [sq_nonneg (2*m*u-(1-2*m)*v),
    mul_le_mul_of_nonneg_left hv (show 0 ≤ 1-2*m by linarith)]

theorem plane_test (m a h q u v J N : ℝ)
    (hm : 0 ≤ m) (hs : 2*m < 1) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hj : J ≤ a*q+(1-q)/2) (hn : N ≤ (u+v)^2)
    (hu : u^2 ≤ q*h) (hv : v^2 ≤ m*(1-q)) (bad : 1 < J+N) :
    (1-a)*(1-2*m) < h := by
  by_contra! h'
  have h1 := plane_square m u v (1-q) hm hs hv (by linarith)
  have h2 := mul_le_mul_of_nonneg_left h' hq
  have h3 := mul_lt_mul_of_pos_left (show 1 < a*q+(1-q)/2+(u+v)^2 by linarith)
    (show 0 < 1-2*m by linarith)
  linarith only [h1,h2,h3,hu]

theorem young (x y : ℝ) : (x+y)^2 ≤ 4/3*x^2+4*y^2 := by
  nlinarith [sq_nonneg (x-3*y)]

theorem tail (a b d m h W x y : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hm : 0 ≤ m) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hx : x^2 = W) (hy : y^2 ≤ m*(b+d)) (hh : a*h ≤ (x+y)^2) :
    a^2*h ≤ 4/3*W + 4*m*(a*b+a*d+b*d) := by
  have hu := young x y
  have ht := mul_le_mul_of_nonneg_left
    (show a*h ≤ 4/3*x^2+4*(m*(b+d)) by linarith) ha
  rw [← hx]
  nlinarith only [ht,mul_le_mul_of_nonneg_right ha' (sq_nonneg x),
    mul_nonneg hm (mul_nonneg hb hd)]

theorem determinant (a b d m h W : ℝ)
    (hm : 0 ≤ m) (hs : 4*m < 1)
    (ha : 1-m < a) (hu : a ≤ 1)
    (hb : 0 ≤ b) (hd : 0 ≤ d) (hd' : d ≤ 1)
    (gap : (1-a)*(1-2*m) < h)
    (tail_bound : a^2*h ≤ 4/3*W + 4*m*(a*b+a*d+b*d)) :
    (1-4*m)*((1-a)*(1-b)*(1-d)) < 4/3*W + 4*m*(a*b+a*d+b*d) := by
  have h1 : 1-4*m ≤ a^2*(1-2*m) := by
    nlinarith [mul_nonneg (show 0 ≤ a^2-(1-2*m) by nlinarith [sq_nonneg (a-1)])
      (show 0 ≤ 1-2*m by linarith)]
  have h2 : (1-b)*(1-d) ≤ 1 := by nlinarith [mul_nonneg hb (sub_nonneg.mpr hd')]
  have h3 := mul_le_mul_of_nonneg_left h2
    (mul_nonneg (sub_nonneg.mpr hs.le) (sub_nonneg.mpr hu))
  have h4 := mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr hu)
  have h5 := mul_lt_mul_of_pos_left gap (pow_pos (show 0 < a by linarith) 2)
  linarith only [h3,h4,h5,tail_bound]

theorem root_transfer (E Y B X U Z : ℝ) (he : 0 < E)
    (hi : Y ≤ E) (lo : 5*E*(E-Y) ≤ 6*B)
    (hu : 0 ≤ U) (hx : X ≤ U) (cert : 0 ≤ 5*E*(E*X-Z)-6*B*U) :
    Z ≤ X*Y := by
  apply le_of_mul_le_mul_left _ (show 0 < 5*E by linarith)
  nlinarith only [cert,mul_le_mul_of_nonneg_right lo hu,
    mul_le_mul_of_nonneg_left hx (mul_nonneg (show 0 ≤ 5*E by linarith)
      (sub_nonneg.mpr hi))]

end DiscreteGeometry.SecondCompound
