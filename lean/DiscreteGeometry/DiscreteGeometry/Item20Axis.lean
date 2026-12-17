import Mathlib

namespace DiscreteGeometry.Axis
set_option autoImplicit false

theorem spectral (a x S l : ℝ)
    (hl : 0 ≤ l) (hs : 8*(S+2*l) ≤ a^2) (hx : x^2 ≤ 6*S) :
    3*a^2/16 ≤ a^2+a*x+(x^2-S)/6-S/3-l := by
  linarith only [hl, hs, hx, sq_nonneg (7*a+8*x), sq_nonneg a]

theorem trace_cost (x y z : ℝ) :
    (x+y+z)^2 ≤ 4*(x^2+y^2+z^2/2) := by
  nlinarith only [sq_nonneg (x-y), sq_nonneg (x+y-z)]

theorem absorb (n j l : ℝ) (hn : 18*n^2 ≤ j^2) :
    3*n^2/4+2*l*n+j^2/12 ≤ l^2+3*j^2/16 := by
  linarith only [hn, sq_nonneg (n-l), sq_nonneg j]

theorem finish (w t l h z : ℝ) (ht : 0 ≤ z+h/2+2*t)
    (hl : 0 ≤ l) (hh : 0 ≤ h) (hz : 0 ≤ z) :
    w/2+7*l/3+7*z/3+t+35*h/18 ≤
    2*(w+4*l+2*h+4*z+4*t)-3/2*(w+4*z/9) := by
  linarith only [ht, hl, hh, hz]

theorem transfer (r d v b : ℝ) (h : r ≤ 2*d+4*v) :
    b/2+3*r/2 ≤ b/2+3*d+6*v := by linarith

theorem cubic (E B Y : ℝ) (he : 0 < E) (hy : 9*E ≤ 11*Y)
    (hb : 81*B ≤ 8*E^2) (hc : Y*(E-Y) ≤ B) : 8*E ≤ 9*Y := by
  by_contra! h
  linarith only [mul_pos (sub_pos.mpr h) (show 0 < 9*Y-E by linarith), hb,hc]


/-- The complementary three-form leaves additional room in the spectral estimate. -/
theorem wide_spectral (a x S l b : ℝ)
    (hl : 2*l ≤ b) (hs : 6*(S+b) ≤ a^2) (hx : x^2 ≤ 6*S) :
    a^2/12 + 2*b ≤ a^2+a*x+(x^2-S)/6-S/3-l := by
  linarith only [hl,hs,hx,sq_nonneg (a+x)]

theorem wide_absorb (n j l : ℝ) (hn : 27*n^2 ≤ 2*j^2) :
    3*n^2/4 + 2*l*n ≤ 4*l^2+j^2/12 := by
  linarith only [hn,sq_nonneg (4*l-n),sq_nonneg j]

theorem wide_finish (w t l h z : ℝ) (ht : 0 ≤ z+h/2+2*t)
    (hl : 0 ≤ l) (hh : 0 ≤ h) (hz : 0 ≤ z) :
    w/2+16*l/3+7*z/3+t+37*h/18 ≤
    2*(w+4*l+2*h+4*z+4*t)-3/2*(w+4*z/9) := by
  linarith only [ht, hl, hh, hz]

theorem newton_ratio (x y : ℝ) (hx : 0 ≤ x) (hu : 2*x ≤ 3)
    (hy : 0 ≤ y) (hv : 63*y ≤ 5) :
    49*y*(1+x)*(1+3*x/35) < 6*(1+3*x*y)^2 := by
  have h : 9*x^2*y*(5/63) ≤ 1 := by
    have hs : x^2 ≤ (3/2:ℝ)^2 := by gcongr; linarith
    linarith only [mul_le_mul_of_nonneg_left hv (sq_nonneg x),hs]
  have ha : y*(1+3*x*(5/63))^2 ≤ (5/63)*(1+3*x*y)^2 := by
    linarith only [mul_nonneg (sub_nonneg.mpr (show y ≤ 5/63 by linarith))
      (sub_nonneg.mpr h)]
  have hb : 49*(5/63)*(1+x)*(1+3*x/35) < 6*(1+3*x*(5/63))^2 := by
    linarith only [hu,sq_nonneg (3-2*x)]
  apply lt_of_mul_lt_mul_right _ (sq_nonneg (1+3*x*(5/63)))
  linarith only [mul_le_mul_of_nonneg_right ha (show 0 ≤ 49*(1+x)*(1+3*x/35) by positivity),
    mul_lt_mul_of_pos_right hb (show 0 < (1+3*x*y)^2 by positivity)]

theorem wide_cubic (E B Y : ℝ) (he : 0 < E) (hy : 9*E ≤ 11*Y)
    (hb : 49*B ≤ 6*E^2) (hc : Y*(E-Y) ≤ B) : 6*E ≤ 7*Y := by
  by_contra! h
  linarith only [mul_pos (sub_pos.mpr h) (show 0 < 7*Y-E by linarith), hb,hc]


theorem three_cost (x y z : ℝ) :
    (x+y+z)^2 ≤ 3*(x^2+y^2+z^2) := by
  linarith only [sq_nonneg (x-y),sq_nonneg (y-z),sq_nonneg (z-x)]

theorem sharp_finish (w t l h z : ℝ) (ht : 0 ≤ z+h/2+2*t)
    (hl : 0 ≤ l) (hh : 0 ≤ h) (hz : 0 ≤ z) :
    w/2+16*l/3+2*z+t+35*h/18 ≤
    7/4*(w+4*l+2*h+4*z+4*t)-5/4*(w+4*z/9) := by
  linarith only [ht, hl, hh, hz]

theorem rotated_loss (b p y z d : ℝ) (hd : 0 ≤ d)
    (h : d*y ≤ z) (he : 6*p ≤ 7*y) (hz : 9*z ≤ 2*b) :
    27*p*d ≤ 7*b := by
  linarith only [h,hz,mul_le_mul_of_nonneg_left he hd]

theorem rotated_transfer (r d v b : ℝ) (h : r ≤ 2*d+4*(7/27)*v)
    (hv : 0 ≤ v) :
    b/2+5*r/4 ≤ b/2+5*d/2+4*v/3 := by
  linarith only [h,hv]


theorem star_weight (x u : ℝ) : 4*x*(u-x) ≤ u^2 := by
  linarith only [sq_nonneg (u-2*x)]

theorem star_projection (p u s t q D B δ : ℝ)
    (hp : 0 < p) (hu : 0 < u) (hs : 0 < s) (hq : 0 ≤ q)
    (hd : 4*D ≤ u^2) (ht : 9*t ≤ 2*u*s)
    (he : 6*(p*s+q*u) ≤ 7*B) (hδ : 0 ≤ δ)
    (hv : p*δ*B ≤ p*t+q*D) : 24*p*δ ≤ 7*u := by
  apply le_of_mul_le_mul_right _ (show 0 < p*s+q*u by positivity)
  linarith only [mul_le_mul_of_nonneg_left hd hq, mul_le_mul_of_nonneg_left ht hp.le,
    mul_le_mul_of_nonneg_left he (mul_nonneg hp.le hδ), hv,
    show 0 ≤ p*u*s by positivity]

theorem star_transfer (r d v b : ℝ) (h : r ≤ 2*d+4*(7/24)*v) :
    b/2+5*r/4 ≤ b/2+5*d/2+35*v/24 := by
  linarith only [h]


theorem residual_cost (x y : ℝ) :
    (x+y)^2 ≤ 4*x^2/3 + 4*y^2 := by
  linarith only [sq_nonneg (x-3*y)]

theorem residual_transfer (E d n F r : ℝ)
    (he : 0 ≤ E) (h : r ≤ 4*d/3 + 8*F*n) :
    30*E*r ≤ 40*E*d+240*E*F*n := by
  linarith only [mul_le_mul_of_nonneg_left h he]

theorem ratio_step (u v A B : ℝ)
    (hu : u ≤ v) (ha : 0 ≤ A^2-B^2*u*v) :
    u*(A+B*v)^2 ≤ v*(A+B*u)^2 := by
  linarith only [mul_nonneg (sub_nonneg.mpr hu) ha]

theorem ratio_second (a b p q k : ℝ)
    (hab : a ≤ b) (hq : k*a*b ≤ q) :
    a*(q+b*(p+k*b)) ≤ b*(q+a*(p+k*a)) := by
  linarith only [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hq)]

theorem exterior_threshold (x y : ℝ) (hx : 1 ≤ x) (hy : 1/2 ≤ y) :
    49*(1+x+y)*(5*x*y/54+5*(x+y)/432+1/1296) <
    6*(x*y+5*(x+y)/12+5/54)^2 := by
  set a := x-1
  set b := y-1/2
  have ha : 0 ≤ a := sub_nonneg.mpr hx
  have hb : 0 ≤ b := sub_nonneg.mpr hy
  have eq : 6*(x*y+5*(x+y)/12+5/54)^2 -
      49*(1+x+y)*(5*x*y/54+5*(x+y)/432+1/1296) =
      6*a^2*b^2+349/54*a^2*b+953/432*a^2+673/54*a*b^2+
      2357/216*a*b+4079/1296*a+111/16*b^2+6197/1296*b+15593/15552 := by
    dsimp [a,b]
    ring
  apply sub_pos.mp
  rw [eq]
  positivity

end DiscreteGeometry.Axis
