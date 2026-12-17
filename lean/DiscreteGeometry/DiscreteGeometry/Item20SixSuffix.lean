import Mathlib

namespace DiscreteGeometry.SixSuffix
set_option autoImplicit false

theorem absorb (a r A B : ℝ) (h : r ≤ a) (ha : 0 ≤ A) (hb : 0 < B+r*A) :
    0 < a*A+B := by
  linarith [mul_nonneg (sub_nonneg.mpr h) ha]

theorem threshold (s p y : ℝ) (hs : 0 < s) (hp : 100*p ≤ 9*s^2)
    (hy : s ≤ 2*y) (eq : y^2 = s*y-p) : 9*s ≤ 10*y := by
  by_contra! h
  have h1 : 0 < 10*y-s := by linarith
  nlinarith [mul_pos (sub_pos.mpr h) h1]

theorem lower (s p y a b c : ℝ) (hs : 0 < s) (hp : 0 ≤ p)
    (hy : 9*s ≤ 10*y) (eq : y^2 = s*y-p) (hc : 0 ≤ c) (ha : a ≤ c) :
    9*s*(b+s*a)-10*p*c ≤ 9*s*(b+y*a) := by
  have h : 0 ≤ s-y := by
    by_contra! h
    nlinarith [mul_pos (show 0 < y by linarith) (neg_pos.mpr h)]
  have h1 := mul_nonneg (sub_nonneg.mpr hy) (mul_nonneg h hc)
  have h2 := mul_nonneg (mul_nonneg hs.le h) (sub_nonneg.mpr ha)
  linarith only [h1,h2,congrArg (fun t : ℝ => t*c) eq]

theorem quadratic (A B C t : ℝ) (h : 0 < A) (hd : B^2 < 4*A*C) :
    0 < A*t^2+B*t+C := by
  apply pos_of_mul_pos_right _ h.le
  nlinarith [sq_nonneg (2*A*t+B)]

end DiscreteGeometry.SixSuffix
