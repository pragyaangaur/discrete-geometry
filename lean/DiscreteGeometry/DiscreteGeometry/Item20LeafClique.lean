import Mathlib

namespace DiscreteGeometry.LeafClique

theorem affine (w a t : ℝ) (ht : 0 < t)
    (hp : w+a*t ≤ w) (hm : w-a*t ≤ w) : a=0 := by
  apply (mul_eq_zero.mp (show a*t=0 by linarith)).resolve_right ht.ne'

theorem secondary (x y t : ℝ) (ht : 0 < t)
    (hp : (x+t)^2+(y-t)^2 ≤ x^2+y^2)
    (hm : (x-t)^2+(y+t)^2 ≤ x^2+y^2) : False := by
  nlinarith [sq_pos_of_pos ht]

theorem mixed (w a b x y t : ℝ) (ht : 0 < t)
    (hp : w+a*t-b*t^2 ≤ w) (hm : w-a*t-b*t^2 ≤ w)
    (sp : w+a*t-b*t^2=w → (x+t)^2+(y-t)^2 ≤ x^2+y^2)
    (sm : w-a*t-b*t^2=w → (x-t)^2+(y+t)^2 ≤ x^2+y^2) : 0 < b := by
  by_contra! h
  have h0 := mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg t)
  apply secondary x y t ht
  · apply sp; linarith
  · apply sm; linarith

theorem planar (n e : ℕ) (hc : n*(n-1)=2*e) (he : e+6 ≤ 3*n) : n ≤ 4 := by
  by_contra! h
  have k : n*(n-1)+n=n*n := by
    rw [← Nat.mul_succ, show (n-1).succ=n by omega]
  nlinarith [Nat.mul_le_mul_left n (show 5 ≤ n by omega)]

theorem skeleton (l b a : ℕ) (hl : l ≤ 4) (hb : 3*b+l ≤ 2*a)
    (ha : a+1=b+l) : b ≤ 2 ∧ a ≤ 5 := by omega

theorem shortening (x y z : ℝ) (h : 1 < x) (he : y+2*x*z-z^2=1)
    (hz : 0 < z) : y < (1-z)^2 := by
  nlinarith [mul_pos (sub_pos.mpr h) hz]

theorem angles (d : ℕ) (h : 0 ≤ (d : ℤ)*(3-d)) : d ≤ 3 := by
  by_contra! h1
  have h2 : (4:ℤ) ≤ d := by omega
  nlinarith

end DiscreteGeometry.LeafClique
