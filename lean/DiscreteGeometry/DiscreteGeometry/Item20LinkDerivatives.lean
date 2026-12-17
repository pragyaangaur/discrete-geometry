import Mathlib

namespace DiscreteGeometry.LinkDerivatives
set_option autoImplicit false

theorem slope (L Y d w y : ℝ) (hw : 0 < w) (hd : 0 < d)
    (hl : Y < L^2) (h : d*Y = w*y) : y < L^2*d/w := by
  apply (lt_div_iff₀ hw).mpr
  nlinarith only [mul_lt_mul_of_pos_left hl hd, h]

theorem link (a b d h r q p y : ℝ) (hh : 0 < h)
    (hb : 0 ≤ b) (hd : 0 ≤ d) (hs : a+b+d ≤ h)
    (hq : a+b+d = q-r) (hp : a*b+a*d+b*d = p) (hy : y < a) :
    r+p/h < q-y := by
  have hle : p ≤ (b+d)*h := by
    nlinarith only [hp, mul_le_mul_of_nonneg_left hs (add_nonneg hb hd),
      sq_nonneg b, sq_nonneg d, mul_nonneg hb hd]
  have := (div_le_iff₀ hh).mpr hle
  linarith

theorem derivative_positive (Y E B : ℝ) (hy : 0 < Y) (hb : 0 ≤ B)
    (he : 6*E < 7*Y) : 0 < 3*Y^2-2*E*Y+B := by
  nlinarith only [mul_lt_mul_of_pos_left he hy, hb, sq_nonneg Y]

theorem reduction (E Y B C Q V W R Z y : ℝ)
    (hc : Y^3-E*Y^2+B*Y-C=0)
    (hd : (3*Y^2-2*E*Y+B)*y = Q*Y^2-V*Y+W) :
    Y*((3*Y^2-2*E*Y+B)*(R+Z-Q+y)) =
    (R*E-V)*Y^2+(W+(Q-2*R)*B)*Y+(3*R-2*Q)*C+Z*(E*Y^2-2*B*Y+3*C) := by
  linear_combination (3*R+3*Z-2*Q)*hc + Y*hd

theorem lower (T a b c d e : ℝ) (ht : 1 ≤ T) (hu : 6*T ≤ 7)
    (ha : 0 ≤ a) (hb : b ≤ 0) (hc : 0 ≤ c) (hd : d ≤ 0) :
    36*e+36*(a+b)+6*b+49*(c+d)-13*c ≤
    36*(e+(a+b)*T+(c+d)*T^2) := by
  have hl : 1 ≤ T^2 := by nlinarith
  have hh : 36*T^2 ≤ 49 := by nlinarith
  nlinarith only [mul_le_mul_of_nonneg_left ht ha, mul_le_mul_of_nonpos_left hu hb,
    mul_le_mul_of_nonneg_left hl hc, mul_le_mul_of_nonpos_left hh hd]

theorem transfer (a b c k : ℝ) (hk : 0 ≤ k) (h : a*b = c^2) (ha : 0 ≤ a)
    (hb : 0 ≤ b) : 0 ≤ k*(a+b-2*c) := by
  apply mul_nonneg hk
  nlinarith [sq_nonneg (a-b), sq_nonneg (a+b-2*c)]

end DiscreteGeometry.LinkDerivatives
