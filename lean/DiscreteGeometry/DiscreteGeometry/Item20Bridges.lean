import Mathlib

namespace DiscreteGeometry.Bridges

theorem slack (L a b h c f : ℝ) (ha : a ≤ h) (hb : b ≤ h)
    (hf : 0 ≤ f) (hc : 0 ≤ c) (ht : L ≤ f*(L-2*h)) :
    (L-a-b)^2+2*L*c ≤ (L-a-b+f*c)^2 := by
  have hm : L ≤ f*(L-a-b) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hm hc, sq_nonneg (f*c)]

theorem deficit (a b L r s t : ℝ) :
    L^2+a^2+b^2-2*L*a*(1-r)-2*L*b*(1-s)+2*a*b*t =
    (L-a-b)^2+2*L*(a*r+b*s)-2*a*b*(1-t) := by ring

theorem credit (a b L r s f : ℝ) :
    L-a-b+f*(a*r+b*s)=L-a*(1-f*r)-b*(1-f*s) := by ring

theorem discard (z l h f r : ℝ) (hf : 0 ≤ f) (hr : 0 ≤ r)
    (hz : (1-f*r)*l ≤ z) (hh : l ≤ h) :
    l-z ≤ f*r*h := by nlinarith [mul_le_mul_of_nonneg_left hh (mul_nonneg hf hr)]

theorem split_charge (a b h f r : ℝ) (hf : 0 ≤ f) (hr : 0 ≤ r)
    (hh : a+b ≤ h) : f*a*r+f*b*r ≤ f*r*h := by
  nlinarith [mul_le_mul_of_nonneg_left hh (mul_nonneg hf hr)]

theorem lift (x : ℝ) (hx : x ≤ 1) : x ≤ (10*x+1)/11 := by linarith

def test (d m g f a c t n : ℕ) : Bool :=
  let L := (1000*m-a)*n
  decide (f*c ≤ a*1000000 ∧ f*t < 1000000000 ∧
      f*(L-200000000) ≥ 1000*L ∧ 200000000 < L ∧
      10000*(1000*m)^d < g*(1000*m-a)^d)

theorem six : test 6 1400 10010 1160 231 198563 7021 (99999/94) = true := by decide +kernel
theorem seven : test 7 400 10110 1440 615 425625 13347 (99999/60) = true := by decide +kernel
theorem eight : test 8 800 10090 1140 886 776450 26545 (99999/48) = true := by decide +kernel
theorem nine : test 9 1100 10100 1100 1200 1084351 33681 (99999/45) = true := by decide +kernel
theorem ten : test 10 825 10180 1125 1450 1284863 35024 (99999/44) = true := by decide +kernel
theorem eleven : test 11 60000 10003 1010 1620 1596027 42300 2000 = true := by decide +kernel

end DiscreteGeometry.Bridges
