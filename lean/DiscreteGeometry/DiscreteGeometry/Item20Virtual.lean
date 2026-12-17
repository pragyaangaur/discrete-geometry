import Mathlib

namespace DiscreteGeometry.Virtual
set_option autoImplicit false

theorem phase (p e h g : ℝ) (he : g * (p-h) = p*e-h) :
    p*(g-e) = (g-1)*h := by
  linarith

theorem cap (p u e h g : ℝ) (hp : 0 < p) (hu : 0 < u)
    (he : 3*e ≤ p^2) (hh : 0 ≤ h) (hb : 27*h ≤ p^3)
    (hc : u*(g-1) ≤ p) (ha : p*(g-e) = (g-1)*h) :
    27*u*g ≤ (9*u+p)*p^2 := by
  apply le_of_mul_le_mul_left _ hp
  linarith only [congrArg (fun z : ℝ => u*z) ha,
    mul_le_mul_of_nonneg_right hc hh, mul_le_mul_of_nonneg_left hb hp.le,
    mul_le_mul_of_nonneg_left he (mul_pos hp hu).le]

theorem upper (p g u a b y : ℝ) (hp : 0 ≤ p) (ha : 0 ≤ a)
    (hy : 0 ≤ y) (hu : g*u ≤ y) (hb : a ≤ u*b)
    (hb0 : 0 ≤ b) (hg : 0 ≤ g) :
    (p+u)*g*a ≤ y*(a+p*b) := by
  have h : g*a ≤ y*b := by
    calc
      _ ≤ g*(u*b) := mul_le_mul_of_nonneg_left hb hg
      _ = (g*u)*b := by ring
      _ ≤ y*b := mul_le_mul_of_nonneg_right hu (by assumption)
  linarith only [mul_le_mul_of_nonneg_left h hp, mul_le_mul_of_nonneg_right hu ha]

theorem cubic (E B C : ℝ) (he : 0 < E) (hc : 0 < C)
    (hb : 121*B ≤ 18*E^2) :
    (9*E/11)^3-E*(9*E/11)^2+B*(9*E/11)-C < 0 := by
  linarith only [hc, mul_le_mul_of_nonneg_left hb he.le]

end DiscreteGeometry.Virtual

namespace DiscreteGeometry.Virtual

theorem spectral (a x s : ℝ) (ha : 0 ≤ a) (hs : 9*s ≤ 2*a^2)
    (hx : x^2 ≤ 6*s) : 0 ≤ a^2+a*x+(x^2-s)/6 := by
  have h : 0 ≤ 6*x+7*a := by
    by_contra! hn
    nlinarith only [hs, hx, ha, hn, mul_neg_of_neg_of_pos hn
      (show 0 < 7*a-6*x by linarith)]
  linarith only [hs, mul_nonneg ha h, sq_nonneg (6*x+7*a), sq_nonneg a]

theorem mixed (a x s : ℝ) (hs : 9*s ≤ 2*a^2) :
    a^2-a*x-(x^2-s)/2 ≤ 29*a^2/18 := by
  linarith only [hs, sq_nonneg (a+x)]

end DiscreteGeometry.Virtual
