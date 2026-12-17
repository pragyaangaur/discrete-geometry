import Mathlib

namespace DiscreteGeometry.TangentGap

theorem height_budget (a s A p c M r : ℝ)
    (hp : 0 < p) (hc : 0 ≤ c) (hb : 1 ≤ 3*p*M*r)
    (he : r^2=3) (hr : 0 < r)
    (hm : 3*M*c ≤ 2*A) (ha : 4*p*A ≤ s^2) (hs : s^2+a=2/3) :
    2*r*c+3*a ≤ 2 := by
  have hl := mul_le_mul_of_nonneg_right hb (mul_nonneg hr.le hc)
  have he' : 3*p*M*r*(r*c)=9*p*M*c := by
    linear_combination 3*p*M*c*he
  nlinarith [mul_le_mul_of_nonneg_left hm hp.le]

theorem gap (a s A p c M r : ℝ) (he : r^2=3)
    (hs : s^2+a=2/3) :
    1-r*c=3*a/2 + 3*(s^2-4*p*A)/2 + 3*p*(2*A-3*M*c)
      + (3*p*M*r-1)*r*c := by
  linear_combination -3*hs/2-3*p*M*c*he

theorem projection_part (a x : ℝ) (ha : 0 ≤ a) (ht : a ≤ 1)
    (hx : 0 ≤ x) : 0 ≤ a*x ∧ a*x ≤ x := by
  constructor <;> nlinarith

theorem convex_vector (x y a b : ℝ)
    :
    a*x+b*y = (1-a)*(1-b)*0+a*(1-b)*x+(1-a)*b*y+a*b*(x+y) := by ring

theorem box (a b x y C : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ha' : a ≤ 1) (hb' : b ≤ 1) (hc : 0 ≤ C)
    (hx : x ≤ C) (hy : y ≤ C) (hs : x+y ≤ C) :
    a*x+b*y ≤ C := by
  rcases le_total a b with h|h
  · nlinarith [mul_le_mul_of_nonneg_left hs ha,
      mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr h)]
  · nlinarith [mul_le_mul_of_nonneg_left hs hb,
      mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr h)]

theorem kinematic (x y a b : ℝ) (ha : 0 ≤ a) (hx : 0 ≤ x)
    (ha' : a^2+b^2=1) (hx' : x^2+y^2=1) (ha0 : a^2=1/3)
    (hy : |y| ≤ 1) (hb : |b| ≤ 1) :
    (x-a)^2 ≤ 12*(y-b)^2 := by
  have hh : (y+b)^2 ≤ 4 := by
    have h := (abs_add_le y b).trans (by linarith : |y|+|b| ≤ 2)
    nlinarith [sq_abs (y+b),abs_nonneg (y+b)]
  have ht : (x-a)^2*(x+a)^2 = (y-b)^2*(y+b)^2 := by
    rw [← mul_pow, ← mul_pow]
    have he : (x-a)*(x+a) = -((y-b)*(y+b)) := by nlinarith
    rw [he,neg_sq]
  nlinarith [mul_le_mul_of_nonneg_left hh (sq_nonneg (y-b)),
    mul_le_mul_of_nonneg_left (show 1/3 ≤ (x+a)^2 by nlinarith) (sq_nonneg (x-a))]

theorem two_centers (a Y S : ℝ) (hy : Y=a^2-S^2) :
    Y+(S-a)^2=2*a*(a-S) := by rw [hy]; ring

theorem excess (a S : ℝ) (h : 0 ≤ S) (hu : S ≤ a) :
    (S-a)^2 ≤ a^2-S^2 := by nlinarith

end DiscreteGeometry.TangentGap
