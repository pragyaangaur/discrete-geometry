import Mathlib
import DiscreteGeometry.Item20SecondCompound

namespace DiscreteGeometry.CycleBound
set_option autoImplicit false

theorem cubic_sign (E B C : ℝ) (he : 0 < E) (hc : 0 ≤ C)
    (hb : 25*B ≤ 3*E^2) :
    (6*E/7)^3-E*(6*E/7)^2+B*(6*E/7)-C < 0 := by
  nlinarith [mul_le_mul_of_nonneg_right hb he.le, pow_pos he 3]

theorem root_gap (E Y B C : ℝ) (he : 0 < E) (hy : 6*E ≤ 7*Y)
    (hu : Y ≤ E) (hc : 0 ≤ C) (root : Y^3-E*Y^2+B*Y-C=0) :
    6*E*(E-Y) ≤ 7*B := by
  apply le_of_mul_le_mul_left _ (show 0 < Y by linarith)
  nlinarith only [mul_le_mul_of_nonneg_right hy
    (mul_nonneg (show 0 ≤ Y by linarith) (sub_nonneg.mpr hu)),root,hc]

theorem small_tail (b d E Y B C : ℝ) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (he : 0 < E) (hy : 6*E ≤ 7*Y) (hc : 0 ≤ C)
    (root : Y^3-E*Y^2+B*Y-C=0)
    (hi : (1+b+d)*Y ≤ E) :
    216*E^2*(b^3+d^3) ≤ 49*B*(b+d) := by
  have hY : 0 < Y := by linarith
  have ht : b+d ≤ 1/6 := by
    apply le_of_mul_le_mul_right _ hY
    linarith
  have hp : Y^2*(b+d) ≤ B := by
    apply le_of_mul_le_mul_left _ hY
    nlinarith only [mul_le_mul_of_nonneg_right hi (sq_nonneg Y),root,hc]
  have hq : 36*E^2*(b+d) ≤ 49*B := by
    have h : 36*E^2 ≤ 49*Y^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hy) (show 0 ≤ 7*Y+6*E by positivity)]
    nlinarith only [hp,mul_le_mul_of_nonneg_right h (add_nonneg hb hd)]
  have h1 : 216*E^2*(b+d)^2 ≤ 49*B := by
    nlinarith only [hq,mul_le_mul_of_nonneg_right ht
      (mul_nonneg (sq_nonneg E) (add_nonneg hb hd))]
  have h2 : b^3+d^3 ≤ (b+d)^3 := by
    nlinarith [mul_nonneg (mul_nonneg hb hd) (add_nonneg hb hd)]
  nlinarith only [mul_le_mul_of_nonneg_right h1 (add_nonneg hb hd),
    mul_le_mul_of_nonneg_left h2 (sq_nonneg E)]

theorem weighted_square (x y : ℝ) : (x+y)^2 ≤ 7/6*x^2+7*y^2 := by
  nlinarith [sq_nonneg (x-6*y)]

theorem cubic_tail (a b d m h U W x y : ℝ)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hm : 0 ≤ m) (hu : 0 ≤ U)
    (hb : 0 ≤ b) (hd : 0 ≤ d) (hx : x^2 = W)
    (hy : y^2 ≤ m*(b^3+d^3)) (ht : b^3+d^3 ≤ U*(b+d))
    (hh : a^3*h ≤ (x+y)^2) :
    a^4*h ≤ 7/6*W + 7*U*m*(a*b+a*d+b*d) := by
  have hp := mul_le_mul_of_nonneg_left ht hm
  have h1 := weighted_square x y
  have h2 := mul_le_mul_of_nonneg_left
    (show a^3*h ≤ 7/6*x^2+7*(m*(U*(b+d))) by linarith) ha
  rw [← hx]
  nlinarith only [h2,mul_le_mul_of_nonneg_right ha' (sq_nonneg x),
    mul_nonneg (mul_nonneg hu hm) (mul_nonneg hb hd)]

theorem power_loss (a m : ℝ) (hm : 0 ≤ m) (hs : 6*m ≤ 1) (ha : 1-m < a) :
    1-6*m ≤ a^4*(1-2*m) := by
  have h1 : 1-2*m ≤ a^2 := by nlinarith [sq_nonneg (a-1)]
  have h2 : 1-4*m ≤ a^4 := by nlinarith [sq_nonneg (a^2-1)]
  nlinarith [mul_le_mul_of_nonneg_right h2 (show 0 ≤ 1-2*m by linarith)]

theorem contradiction (a b d m h U W : ℝ)
    (hm : 0 ≤ m) (hs : 6*m ≤ 1) (ha : 1-m < a) (hu : a ≤ 1)
    (hb : 0 ≤ b) (hd : 0 ≤ d) (hd' : d ≤ 1)
    (gap : (1-a)*(1-2*m) < h)
    (tail_bound : a^4*h ≤ 7/6*W + 7*U*m*(a*b+a*d+b*d))
    (cert : 7/6*W + 7*U*m*(a*b+a*d+b*d) ≤ (1-6*m)*((1-a)*(1-b)*(1-d))) :
    False := by
  have h1 := power_loss a m hm hs ha
  have h2 : (1-b)*(1-d) ≤ 1 := by nlinarith [mul_nonneg hb (sub_nonneg.mpr hd')]
  have h3 := mul_le_mul_of_nonneg_left h2
    (mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hu))
  have h4 := mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr hu)
  have h5 := mul_lt_mul_of_pos_left gap (pow_pos (show 0 < a by linarith) 4)
  linarith only [h3,h4,h5,tail_bound,cert]

theorem polynomial_transfer (S T E B A D Y W n U : ℝ)
    (hs : 0 ≤ S) (ht : 0 ≤ T) (ha : 0 ≤ A)
    (gap : 6*E*(E-Y) ≤ 7*B)
    (cert : 294*E*W+343*S*B*n*U ≤
      36*S*T*((6*E^2-7*B)*A-6*E*D)) :
    294*E*W+343*S*B*n*U ≤ 216*E*S*T*(A*Y-D) := by
  have h := mul_le_mul_of_nonneg_left gap
    (show 0 ≤ 36*S*T*A by positivity)
  linarith only [h,cert]

theorem delta_identity (S Y E B C L U V : ℝ)
    (root : Y^3-E*Y^2+B*Y-C=0) :
    Y*(S^2*Y^3-(S^2*E-S*L)*Y^2+U*Y-V) =
    Y*((S*L*E+U-S^2*B)*Y-(S*L*B+V-S^2*C))+S*L*C := by
  have h := congrArg (fun x : ℝ => (S^2*Y+S*L)*x) root
  linarith only [h]

theorem weight_factor (S E n Y : ℝ) (hs : 0 < S) (he : 0 < E)
    (hy : 6*E ≤ 7*Y) (hn : 0 ≤ n) (bound : 7*n ≤ S*E) :
    0 ≤ (S*E-7*n)/(S*E) ∧ (S*E-7*n)/(S*E) ≤ 1-6*(n/(S*Y)) := by
  have hy' : 0 < Y := by linarith
  constructor
  · exact div_nonneg (sub_nonneg.mpr bound) (by positivity)
  · field_simp
    nlinarith [mul_le_mul_of_nonneg_right hy hn]
end DiscreteGeometry.CycleBound
