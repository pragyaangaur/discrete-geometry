import Mathlib

namespace DiscreteGeometry.Graded

theorem midpoint_factor (a d e : ℝ) :
    d*e+a*(a+d+e)=(a+d)*(a+e) := by ring

theorem slope (a d e : ℝ) (ha : 0 ≤ a) (hd : 0 ≤ d) (he : 0 ≤ e)
    (h : 0 < a+d+e) :
    e ≤ (d+e)*(a+e)/(a+d+e) ∧
      d*a/(a+d) ≤ (d+e)*(a+e)/(a+d+e) := by
  constructor
  · rw [le_div_iff₀ h]
    nlinarith
  · by_cases hb : 0 < a+d
    · rw [div_le_div_iff₀ hb h]
      nlinarith [mul_nonneg (sq_nonneg d) he, mul_nonneg (sq_nonneg a) he,
        mul_nonneg (sq_nonneg e) ha, mul_nonneg (sq_nonneg e) hd,
        mul_nonneg (mul_nonneg ha hd) he]
    · have : a=0 := by linarith
      rw [this,mul_zero,zero_div]
      positivity

theorem suffix (x a b : ℝ) (hx : b ≤ x) (ha : a ≤ b) :
    a*(x-a) ≤ b*(x-b)+a*(b-a) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr ha)]

theorem small_start (a b x F : ℝ) (ha : 0 ≤ a)
    (hx : b ≤ x) (hh : 2*a ≤ x) (h : a*(x-a) ≤ F) :
    a*b ≤ 2*F := by nlinarith

theorem late_start (a b x F : ℝ) (hb : a ≤ b)
    (hx : b ≤ x) (hh : x ≤ 2*a) (h : a*(x-a) ≤ F) :
    x*(x-a) ≤ 2*F := by nlinarith

theorem large_right (a b x F : ℝ) (ha : 0 ≤ a)
    (hx : x ≤ a) (hh : 2*a ≤ b) (h : a*(b-x) ≤ F) :
    a*b ≤ 2*F := by nlinarith

theorem discrete_hardy (a b H : ℝ) (ha : 0 < a) (hb : 0 < b) :
    a/b*(b-a)*(H/a)^2=H^2*(1/a-1/b) := by
  field_simp

theorem oversized (a b d m c : ℝ) (hc : 0 < c) (hb : 0 < b)
    (hm : 0 ≤ m) (hl : c*a*d ≤ m) :
    a*d*m/b ≤ m^2/(c*b) := by
  rw [div_le_div_iff₀ hb (by positivity : 0 < c*b)]
  nlinarith [mul_le_mul_of_nonneg_right hl (mul_nonneg hm hb.le)]

theorem loss (L D : ℝ) (h : D ≤ L/2) (hl : 0 ≤ L) :
    L*(L-D) ≥ L^2/2 := by nlinarith

theorem before (x y d : ℝ) :
    (x+d)*(x+d)-y-d^2=(x*x-y)+2*x*d := by ring

theorem tail (x d : ℝ) :
    (x+d)^2=x^2+2*d*(x+d)-d^2 := by ring

theorem collapse (u v r : ℝ) (hr : 0 < r) (h1 : r ≤ u)
    (h2 : r ≤ v) (hs : u+v=0) : False := by linarith

end DiscreteGeometry.Graded
