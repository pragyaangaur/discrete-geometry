import Mathlib

namespace DiscreteGeometry.Strain

theorem balanced (p q c : ℝ) :
    (1-p^2)^2+(1-q^2)^2+2*(c-p*q)^2 =
    2+2*c^2-2*(p^2+q^2)-4*c*p*q+(p^2+q^2)^2 := by ring

theorem projection_trace (c : ℝ) :
    1-c^2-(c^2-1)=2*(1-c^2) := by ring

theorem mixed (M q B r : ℝ)
    (h : ∀ t : ℝ, 0 ≤ 2*q+6*M*r*t+M*B*t^2)
    (hm : 0 < M) (hb : B ≤ 2*r) :
    9*M*r ≤ 4*q := by
  nlinarith [h (-3/2), mul_le_mul_of_nonneg_left hb hm.le]

theorem pair_bound (M q c B : ℝ)
    (h : ∀ t : ℝ, 0 ≤ 2*q+12*M*(1-c^2)*t+M*B*t^2)
    (hm : 0 < M) (hb : B ≤ 4*(1-c^2)) :
    9*M*(1-c^2) ≤ 2*q := by
  have ht := mixed M q B (2*(1-c^2)) (by intro t; linarith [h t])
    hm (by linarith)
  linarith

theorem branch (M q : ℝ) (h : 9*M*(1-(-1/2)^2) ≤ 2*q) :
    27*M ≤ 8*q := by linarith

theorem transverse (M q b D : ℝ) (h : 27*M ≤ 8*q)
    (he : q=D*b) (hd : D^2=3/4) : 243*M^2 ≤ 16*b^2 ∨ M < 0 := by
  rcases lt_or_ge M 0 with hm|hm
  · exact Or.inr hm
  left
  have hs := pow_le_pow_left₀ (by linarith : 0 ≤ 27*M) h 2
  have hq : q^2=3/4*b^2 := by rw [he,mul_pow,hd]
  nlinarith

theorem tangent_cap (a s r p M : ℝ)
    (hs : 3*M*p ≤ s^2) (hr : s^2 ≤ (1-a)*r) (he : r=2/3) :
    a ≤ 1-9*p*M/2 := by
  rw [he] at hr
  linarith

theorem helix_cap (a p M D : ℝ) (h : a ≤ 1-9*p*M/2)
    (hb : 2*D ≤ 9*p*M) : a ≤ 1-D := by linarith

theorem directional (x y a b z : ℝ) (ha : a^2+b^2=1)
    (hz : z = a*x+b*y) :
    (a*y-b*x)^2 = x^2+y^2-z^2 := by
  rw [hz]
  linear_combination (x^2+y^2)*ha

theorem near_cap (a t r s : ℝ) (hr : 0 < r)
    (hs : s ≤ a*t+r) (hx : 0 ≤ s-a*t) :
    (s-a*t)^2 ≤ r^2 := by nlinarith

theorem conv_slope (w g b d : ℝ) (h : ∀ t : ℝ, 0 < t → w+t*g ≤ d+t*b) :
    g ≤ b := by
  by_contra! hb
  let t := (|d-w|+1)/(g-b)
  have ht : 0 < t := div_pos (by positivity) (by linarith)
  have he : t*(g-b)=|d-w|+1 := div_mul_cancel₀ _ (by linarith)
  nlinarith [h t ht, le_abs_self (d-w)]

end DiscreteGeometry.Strain
