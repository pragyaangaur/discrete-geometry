import Mathlib

namespace DiscreteGeometry.Curvature

theorem integral_point (x y h : ℝ) (hy : 0 < y)
    (hx : x^2 ≤ h^2) : x^2/(y^2+h^2) ≤ 1-y^2/(y^2+x^2) := by
  have h0 : 0 < y^2+h^2 := by positivity
  have h1 : 0 < y^2+x^2 := by positivity
  have he : 1-y^2/(y^2+x^2)=x^2/(y^2+x^2) := by
    field_simp
    ring
  rw [he]
  exact div_le_div_of_nonneg_left (sq_nonneg x) h1 (by linarith)

theorem increasing (p y h S : ℝ) (hp : 0 < p) (hy : 0 < y)
    (hb : p*y ≤ 1) (hs : 0 ≤ S) :
    p^2*S/(3*(1+p^2*h^2)) ≤ S/(3*(y^2+h^2)) := by
  rw [div_le_div_iff₀ (by positivity : 0 < 3*(1+p^2*h^2))
    (by positivity : 0 < 3*(y^2+h^2))]
  have h2 : (p*y)^2 ≤ 1 := by nlinarith [mul_pos hp hy]
  nlinarith [mul_le_mul_of_nonneg_right h2 hs]

theorem discrete_bound (p y h S B W : ℝ) (hp : 0 < p) (hy : 0 < y)
    (hb : p*y ≤ 1) (hs : 0 ≤ S) (hB : 0 < B) (hw : W ≤ B*(p*y))
    (hi : S/(3*(y^2+h^2)) ≤ 1-p*y) :
    W ≤ B*(1-p^2*S/(3*(1+p^2*h^2))) := by
  have hh := (increasing p y h S hp hy hb hs).trans hi
  nlinarith [mul_le_mul_of_nonneg_left hh hB.le]

theorem kernel (s x : ℝ) (hx : 0 ≤ x) (hs : x ≤ s) :
    0 ≤ x*(s-x)/2 ∧ x*(s-x)/2 ≤ s^2/8 := by
  constructor
  · exact div_nonneg (mul_nonneg hx (sub_nonneg.mpr hs)) (by norm_num)
  · nlinarith [sq_nonneg (s-2*x)]

theorem interpolation (c a r x e b : ℝ) :
    x+b*(a+e*(r-c))-(1-e*b)*(x+b*a)-e*b*r =
       e*b*(x+b*a-c) := by ring

theorem variance (x y : ℝ) :
    (x-y)^2=x^2+y^2-2*x*y := by ring

theorem moment (s : ℝ) :
    s^3/3-s*s^2/2 + s^3/4 = s^3/12 := by ring

theorem scale (x : ℝ) :
    1-(1-x)^3=3*x-3*x^2+x^3 := by ring

theorem curvature_gap (p K B : ℝ) (hb : 0 < B)
    (hk : K < 8*p^2/3) : 3*B*(K/12-K/24) < B*p^2/3 := by
  nlinarith [mul_lt_mul_of_pos_left hk hb]

theorem finite (W C B x y : ℝ)
    (hw : B-W ≤ x) (hc : C ≤ B-y) (h : x < y) : C < W := by
  linarith

end DiscreteGeometry.Curvature
