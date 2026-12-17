import Mathlib

namespace DiscreteGeometry.CliffordDefect
set_option autoImplicit false

theorem first_spectral (a S x : ℝ) (ha : 0 ≤ a) (hs : 6*S ≤ a^2)
    (hx : -a ≤ x) : 0 ≤ a^2+a*x+(x^2-S)/6 := by
  nlinarith [mul_nonneg ha (show 0 ≤ x+a by linarith), sq_nonneg (x+a)]

theorem second_spectral (a S x : ℝ) (hs : 6*S ≤ a^2) :
    a^2-a*x-(x^2-S)/2 ≤ 19*a^2/12 := by
  nlinarith [sq_nonneg (x+a)]

theorem trace_expansion (a z D r w t c pr prr rrr pcc rcc q : ℝ)
    (hd : D = a^2*z+2*a/3*pr+r+(w-t^2)/2+c)
    (hq : q = 2*a^3*pr+6*a^2*r+3*a*prr+rrr+3*a*pcc+3*rcc) :
    a^2*(D-a^2*z)-q/3 =
    a^2/2*(w-t^2)+(-a^2*r-a*prr-rrr/3)+(a^2*c-a*pcc-rcc) := by
  linear_combination a^2*hd - hq/3

theorem defect (U z D w t c x y q b : ℝ)
    (hu : 0 ≤ U) (hw : 0 ≤ w) (hx : x ≤ 0) (hy : y ≤ 19*U/12*c)
    (hb : U*(w+2*c) ≤ b)
    (hd : U*(D-U*z)-q/3 = U/2*(w-t^2)+x+y) :
    U*(D-U*z) ≤ q/3+19/24*b := by
  nlinarith only [hx, hy, hb, hd, mul_nonneg hu hw, mul_nonneg hu (sq_nonneg t)]

theorem increasing (U Y N D : ℝ) (hu : Y < U) (hy : 0 < Y)
    (hn : 2*N ≤ 3*Y) (hd : 0 ≤ D) :
    Y*(D-Y*(N-Y)) < U*(D-U*(N-U)) := by
  have h : 0 < D+U^2+U*Y+Y^2-N*(U+Y) := by
    nlinarith only [hd, mul_le_mul_of_nonneg_right hn (show 0 ≤ U+Y by linarith),
      mul_pos (sub_pos.mpr hu) hy, sq_nonneg (U-Y)]
  nlinarith only [mul_pos (sub_pos.mpr hu) h]

theorem criterion (Y E m D B C : ℝ) (h : Y^3-E*Y^2+B*Y-C=0) :
    Y*(D-Y*(E-m-Y)) = Y*(D+E*m-B)+C-m*Y*(E-Y) := by
  linear_combination h

end DiscreteGeometry.CliffordDefect
