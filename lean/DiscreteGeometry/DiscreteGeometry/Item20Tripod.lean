import Mathlib

namespace DiscreteGeometry.Tripod

theorem sorted_range (a b c x y z t : ℝ) (h : a+b+c=0)
    (ha : -t ≤ a) (hc : c ≤ t) (hx : x ≤ y) (hy : y ≤ z) :
    a*x+b*y+c*z ≤ t*(z-x) := by
  have he : a*x+b*y+c*z=a*(x-y)+c*(z-y) := by linear_combination y*h
  rw [he]
  nlinarith

theorem half_range (x y z : ℝ) (hx : x ≤ y) (hy : y ≤ z) :
    |x-y|+|y-z|+|z-x|=2*(z-x) := by
  rw [abs_of_nonpos (sub_nonpos.mpr hx), abs_of_nonpos (sub_nonpos.mpr hy),
    abs_of_nonneg (sub_nonneg.mpr (hx.trans hy))]
  ring

theorem fourth (x y z : ℝ) (h : x+y+z=0) :
    2*(x^4+y^4+z^4)=(x^2+y^2+z^2)^2 := by
  rw [show z = -x-y by linarith]
  ring

theorem fourth_gap (x y z r : ℝ) (h : x+y+z=0)
    (hr : r=x^2+y^2+z^2) :
    (x^2-1/3)^2+(y^2-1/3)^2+(z^2-1/3)^2 =
    (r-1)^2/2+(r-1)/3+1/6 := by
  rw [hr]
  linear_combination fourth x y z h / 2

theorem variance_pair (x y : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    (x^2-y^2)^2 ≤ 4*(x-y)^2 := by
  have ha : |x+y| ≤ 2 := (abs_add_le x y).trans (by linarith)
  have hb : (x+y)^2 ≤ 4 := by
    nlinarith [(abs_le.mp ha).1,(abs_le.mp ha).2]
  rw [show x^2-y^2=(x+y)*(x-y) by ring,mul_pow]
  exact mul_le_mul_of_nonneg_right hb (sq_nonneg _)

theorem pair_average (I : Finset ℕ) (p x : ℕ → ℝ)
    (h : ∑ i ∈ I, p i = 1) :
    ∑ i ∈ I, ∑ j ∈ I, p i*p j*(x i-x j)^2 =
    2*((∑ i ∈ I, p i*x i^2)-(∑ i ∈ I, p i*x i)^2) := by
  calc
    _ = ∑ i ∈ I, ∑ j ∈ I, (p i*x i^2*p j + p i*(p j*x j^2) -
      (2*(p i*x i))*(p j*x j)) := by
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intros; ring
    _ = _ := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul, h]
      ring

theorem budget (A B C d : ℝ) (h : 1/6 ≤ d)
    (hs : d ≤ 4*(2-(A+B+C))) : A+B+C ≤ 47/24 := by linarith

theorem obstruction (a p M r D : ℝ) (ha : 0 < a)
    (hm : a ≤ 9*p*M) (hr : r ≤ 47/24)
    (h : 9*p*M ≤ a*r/2+p*a*D) : 1/48 ≤ p*D := by
  apply le_of_mul_le_mul_left _ ha
  nlinarith

theorem zero_sum_integer (a b c : ℤ) (h : a+b+c=0)
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1) :
    a*b*c=0 := by
  rw [abs_le] at ha hb hc
  have ht : a=0 ∨ b=0 ∨ c=0 := by omega
  rcases ht with h1|h1|h1 <;> simp [h1]

theorem opposite (p q : ℕ) (hp : p ≤ 1) (hq : q ≤ 1) :
    |(p:ℤ)-q| ≤ 1 := by rw [abs_le]; omega

end DiscreteGeometry.Tripod
