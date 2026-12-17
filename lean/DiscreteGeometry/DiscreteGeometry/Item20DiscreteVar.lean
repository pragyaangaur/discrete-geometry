import Mathlib

namespace DiscreteGeometry.DiscreteVar

theorem gram (a b d f : ℝ) :
    (a*d-b*f)^2 + (a*f+b*d)^2 = (a^2+b^2)*(d^2+f^2) := by ring

theorem linear (a b d f X Z : ℝ) :
    (a*Z+d*X)*(a*d-b*f)+(b*Z+f*X)*(a*f+b*d) =
    Z*d*(a^2+b^2)+X*a*(d^2+f^2) := by ring

theorem expand (a b d f X Z G t : ℝ) :
    (a*Z+d*X+t*(a*d-b*f))^2+(b*Z+f*X+G+t*(a*f+b*d))^2 =
    Z^2*(a^2+b^2)+X^2*(d^2+f^2)+G^2+2*X*Z*(a*d+b*f)+
    2*G*(b*Z+f*X)+2*t*(Z*d*(a^2+b^2)+X*a*(d^2+f^2)+G*(a*f+b*d))+
    t^2*(a^2+b^2)*(d^2+f^2) := by ring

theorem major (a b d f X Z G t : ℝ)
    (hx : 0 ≤ X) (hz : 0 ≤ Z) (hg : 0 ≤ G) :
    (a*Z+d*X+t*(a*d-b*f))^2+(b*Z+f*X+G+t*(a*f+b*d))^2 ≤
    (|a| * Z+|d| * X+|t| * (|a| * |d| - |b| * |f|))^2+
    (|b| * Z+|f| * X+G+|t| * (|a| * |f| + |b| * |d|))^2 := by
  rw [expand, expand |a|]
  simp only [sq_abs]
  have h₁ : a*d+b*f ≤ |a| * |d| + |b| * |f| := by
    rw [← abs_mul, ← abs_mul]
    exact add_le_add (le_abs_self _) (le_abs_self _)
  have h₂ : b*Z+f*X ≤ |b| * Z+|f| * X := by
    gcongr <;> exact le_abs_self _
  have h₃ : 2*t*(Z*d*(a^2+b^2)+X*a*(d^2+f^2)+G*(a*f+b*d)) ≤
      2 * |t| * (Z * |d| * (a^2+b^2)+X * |a| * (d^2+f^2)+G*(|a| * |f| + |b| * |d|)) := by
    apply le_trans (le_abs_self _)
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply le_trans (abs_add_le _ _)
    apply add_le_add
    · apply le_trans (abs_add_le _ _)
      simp only [abs_mul, abs_of_nonneg hx, abs_of_nonneg hz,
        abs_of_nonneg (by positivity : 0 ≤ a^2+b^2),
        abs_of_nonneg (by positivity : 0 ≤ d^2+f^2)]
      exact le_rfl
    · rw [abs_mul, abs_of_nonneg hg, ← abs_mul, ← abs_mul b d]
      exact mul_le_mul_of_nonneg_left (abs_add_le _ _) hg
  have u := mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 2*X*Z)
  have v := mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 2*G)
  linarith only [u,v,h₃]

theorem planar (a b d f c s : ℝ) (h : c^2+s^2=1) :
    (a+d*c+f*s)^2+(b+d*s-f*c)^2 =
    a^2+b^2+d^2+f^2+2*((a*d-b*f)*c+(a*f+b*d)*s) := by
  linear_combination (d^2+f^2)*h

theorem cauchy (R S c s : ℝ) (h : c^2+s^2=1) :
    (R*c+S*s)^2 ≤ R^2+S^2 := by
  have e : R^2+S^2-(R*c+S*s)^2=(R*s-S*c)^2 := by
    linear_combination -(R^2+S^2)*h
  linarith [sq_nonneg (R*s-S*c)]

theorem tangent (r q t : ℝ) (ht : 0 < t) :
    r*q ≤ t/2*q^2+r^2/(2*t) := by
  field_simp
  nlinarith [sq_nonneg (r-t*q)]

theorem contact (r q t : ℝ) (ht : 0 < t) (h : t*q=r) :
    r*q = t/2*q^2+r^2/(2*t) := by
  rw [← h]
  field_simp
  ring

theorem dual (R S c s v : ℝ) (h : 0 < v) (e : v^2=R^2+S^2)
    (hc : c=R/v) (hs : s=S/v) : R*c+S*s=v := by
  rw [hc,hs]
  field_simp
  nlinarith

theorem signs (s : ℝ) (h : s^2=1) (a b : ℝ) :
    (s*a)^2+(s*b)^2=a^2+b^2 := by
  linear_combination (a^2+b^2)*h

theorem join (v w B : ℝ) (h : |v| + |w| ≤ B) :
    |v+w| ≤ B := (abs_add_le _ _).trans h

end DiscreteGeometry.DiscreteVar
