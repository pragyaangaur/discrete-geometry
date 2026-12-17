import Mathlib

namespace DiscreteGeometry.TraceLimit
set_option autoImplicit false

theorem principal (x y z c : ℝ) (hc : c ≤ 1)
    (hs : x+y+z ≤ 3*(1-c)) (hn : 0 ≤ x+y+z) :
    x*y+x*z+y*z ≤ 3*(1-c)^2 := by
  have h := mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ 3*(1-c)+(x+y+z) by linarith)
  linarith only [h, sq_nonneg (x-y), sq_nonneg (x-z), sq_nonneg (y-z)]

theorem small (s : ℝ) (hs : s ≤ 1/16) :
    3/32 ≤ 1/2-5*s/2-1/8-5*s/3 := by
  linarith

theorem cross (x y : ℝ) :
    2*x*y ≤ x^2/8+8*y^2 := by
  linarith only [sq_nonneg (x-8*y)]

theorem trace_bound (x y z : ℝ) :
    (x+y+z)^2/3 ≤ 2*x^2/3+4*y^2/3+4*z^2/3 := by
  linarith only [sq_nonneg (x-y-z),sq_nonneg (y-z)]

theorem cost (w l h z t : ℝ) (hm : 0 ≤ z+h/2+2*t) (hz : 0 ≤ z) :
    w+4*l+2*h+4*z+4*t ≥ w+4*l+h+2*z := by
  linarith

theorem sharp (w l h z t j r : ℝ)
    (hm : 0 ≤ z+h/2+2*t) (hz : 0 ≤ z)
    (hr : r ≤ w+j) (hc : 0 ≤ 9*r+60*t+100*l) :
    (w+4*l+2*h+4*z+4*t)/2-2*l/3-t-z/3-3*j/32 ≤
    19/32*(w+4*l+2*h+4*z+4*t) := by
  linarith

theorem gap (x y : ℝ) :
    19/32*(4*(x+y)^2) -
      (y^2+4*x*y-x^2-8*x*y*(x+y)+3*(x+y/3)^2) =
      (3*x-5*y)^2/24+8*x*y*(x+y) := by ring

theorem optimal (y : ℝ) :
    (3*(5*y/3)-5*y)^2/24+8*(5*y/3)*y*(5*y/3+y) =
      (5*y/4)*(4*(5*y/3+y)^2) := by ring

end DiscreteGeometry.TraceLimit

namespace DiscreteGeometry.TraceLimit

theorem spectral (x s S L : ℝ) (hx : x^2 ≤ 6*S)
    (hs : S+2*L ≤ s) (hb : s ≤ 1/16) (hl : 0 ≤ L) :
    13/32 ≤ 1+x+(x^2-S)/6-S/3-L := by
  have ho : -5/8 ≤ x := by nlinarith only [hx, hs, hb, hl]
  linarith only [hs, hb, ho, sq_nonneg (x+5/8)]

theorem jacobi_cost (x y : ℝ) :
    x*y ≤ x^2/4+y^2 := by
  linarith only [sq_nonneg (x-2*y)]

theorem absorb (s j : ℝ) (hs : s ≤ 1/16) (hj : 0 ≤ j) :
    (-13/32+1/4+s)*j ≤ -(3/32)*j := by
  nlinarith only [mul_le_mul_of_nonneg_right hs hj]

theorem quadratic (s a q l : ℝ) (ha : 0 ≤ a) (hs : a ≤ s)
    (hq : 0 ≤ q) (hl : 0 ≤ l) :
    (5*a/2+(s-a)/2+2*a+2*s)*q+16*s*l/9 ≤
      (13*s/2)*(q+4*l) := by
  linarith only [mul_le_mul_of_nonneg_right hs hq,
    mul_le_mul_of_nonneg_right hs hl, mul_nonneg ha hl]

theorem profile (r x : ℝ) :
    144*(9-4*r)*(r*(1+2*x)^2/9-3*x^2/4-(1-x)^2/4) =
      27*(16*r-9)-((36-16*r)*x-(8*r+9))^2 := by ring

theorem endpoint (x : ℝ) :
    9/8*(1+2*x)^2/9-3*x^2/4-(1-x)^2/4 =
      3/8-(1-x)^2/2 := by ring

theorem leading_trace (w l z t r D : ℝ)
    (hr : r ≤ 3*w) (hl : 0 ≤ l) (hz : 0 ≤ z)
    (hd : w+4*l-4*t ≤ D) (he : w+4*l+2*z ≤ D) :
    r+4*l/9-4*t/3+4*z/9 ≤ 3*D := by
  linarith

end DiscreteGeometry.TraceLimit
