import Mathlib

namespace DiscreteGeometry.Swept

theorem gram (a b c d : ℝ) :
    (a^2+b^2)*(c^2+d^2)-(a*c+b*d)^2=(a*d-b*c)^2 := by ring

theorem cross_term (x y u v z w : ℝ) :
    (x*z+y*w)^2+(u*z+v*w)^2 =
      (x^2+u^2)*z^2+(y^2+v^2)*w^2+2*(x*y+u*v)*z*w := by ring

theorem reflected (q h a : ℝ) (hq : 0 < q) :
    q*(a-2*(a*q)/q) = -(q*a) ∧
      h*(a-2*(a*q)/q) - h*a = -2*h*a := by
  rw [show 2*(a*q)/q=2*a by field_simp]
  constructor <;> ring

theorem derivative_cancel (r q h v a b : ℝ) (hq : 0 < q) :
    ((r-4*h*v/q)*q+a*b-2*h*(-v)) -
       (r*q+a*b-2*h*v)=0 := by
  field_simp
  ring

theorem monotone (h v w u q : ℝ) (hh : 0 < h) (hv : v < 0)
    (_hw : 0 ≤ w) (hu : 0 ≤ u) (hq : 0 < q) :
    0 ≤ -4*v*(h*w^2/q+u) := by
  exact mul_nonneg (by nlinarith) (by positivity)

theorem strict (h v w u q : ℝ) (hh : 0 < h) (hv : v < 0)
    (hw : 0 < w) (hu : 0 ≤ u) (hq : 0 < q) :
    0 < -4*v*(h*w^2/q+u) := by
  exact mul_pos (by nlinarith) (by positivity)

theorem ratio (a b c d : ℝ) (h : a+b=c+d) : a-c=d-b := by linarith

theorem reverse_choice (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    c-2*a*b ≤ c+2*a*b := by nlinarith

theorem endpoint (v w : ℝ) (hw : w ≤ -|v|)
    (h : 0 ≤ v) : w ≤ -v := by rw [abs_of_nonneg h] at hw; exact hw

theorem cubic (r a : ℝ) (ha : a^2=3) :
    2-3*a*r*(1-r^2)=(a*r-1)^2*(a*r+2) := by
  linear_combination -a*r^3*ha

theorem helix (r a : ℝ) (hr : 0 ≤ r) (ha : 0 < a) (he : a^2=3) :
    3*a*r*(1-r^2) ≤ 2 := by
  have hh := cubic r a he
  nlinarith [mul_nonneg (sq_nonneg (a*r-1)) (show 0 ≤ a*r+2 by positivity)]

end DiscreteGeometry.Swept
