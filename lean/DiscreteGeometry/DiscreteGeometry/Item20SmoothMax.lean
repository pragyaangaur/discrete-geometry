import Mathlib

namespace DiscreteGeometry.SmoothMax

theorem strip (t r b d : ℝ) (ht : 0 < t)
    (hr' : r ≤ 1/2) (hb : 0 ≤ b) (hd : 0 ≤ d) (hd' : d ≤ b*t/4) :
    b*t/4 ≤ (1-r)*b*t-2*r*d := by
  nlinarith [mul_le_mul_of_nonneg_right hr' (mul_nonneg hb ht.le),
    mul_le_mul_of_nonneg_right hr' hd]

theorem transverse (a t y C : ℝ) (ht : 0 < t)
    (h : a*y*t ≤ C*t^2) (hh : C*t < a*y) : False := by
  nlinarith [mul_lt_mul_of_pos_right hh ht]

theorem tree (hl hr al ar x y : ℝ) :
    (hl+hr+x+y)-2*(al+ar+y)=(hl-2*al)+(hr-2*ar)+x-y := by ring

theorem sphere (h a b : ℝ) :
    a-b=((h-2*b)-(h-2*a))/2 := by ring

theorem insertion (i j k : ℝ) (hi : i^2=1) : i*(i*j*k)=j*k := by
  linear_combination j*k*hi

theorem lump (L d s : ℝ) (hs : 0 ≤ s) (hu : s ≤ d) (hl : 0 ≤ L) :
    s^2*L ≤ d*s*L := by
  nlinarith [mul_le_mul_of_nonneg_right hu (mul_nonneg hs hl)]

theorem convex_speed (a b x y : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : a+b=1) (hx : x^2 ≤ 1) (hy : y^2 ≤ 1) :
    (a*x+b*y)^2 ≤ 1 := by
  have he : (a*x+b*y)^2 + a*b*(x-y)^2 =
      (a+b)*(a*x^2+b*y^2) := by ring
  rw [hs,one_mul] at he
  nlinarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb,
    mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x-y))]

theorem drift (q h g v : ℝ) (hq : 0 < q) :
    2*h*(g-v)/q*q-2*h*(g-v)=0 := by field_simp; ring

theorem radicand (h q b c g v : ℝ) (hh : 0 ≤ h) (hq : 0 < q)
    (hc : 0 < c) (hv : v < g) :
    0 < 2*(g-v)*(h*b^2/q+c) := by
  have : 0 < g-v := by linarith
  positivity

theorem optimal (g v W : ℝ) (hv : v ≤ g) (hg : W ≤ -g)
    (he : -v ≤ W) : g=v := by linarith

theorem strong (a b c : ℝ) (h : a=1) (h' : b=1) (hb : c=1) :
    a+b-2*c=0 := by linarith

theorem orientation (a b y : ℝ)
    (hs : a+b=1) (hy : 0 < y) (he : y=(a-b)*y) : b=0 := by
  nlinarith

end DiscreteGeometry.SmoothMax
