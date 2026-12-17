import Mathlib

namespace DiscreteGeometry.Subdivide

open Finset

theorem bends (r j : ℕ) :
    (∑ i ∈ range j, ((r : ℝ)-1-2*i)) = j*((r : ℝ)-j) := by
  induction j with
  | zero => simp
  | succ j ih => rw [sum_range_succ, ih]; push_cast; ring

theorem bend_squares (r : ℕ) :
    3*(∑ i ∈ range r, ((r : ℝ)-1-2*i)^2) = (r : ℝ)^3-r := by
  suffices h : ∀ j : ℕ, 3*(∑ i ∈ range j, ((r : ℝ)-1-2*i)^2) =
      3*j*((r : ℝ)-j)^2+(j:ℝ)^3-j by simpa using h r
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ, mul_add, ih]
    push_cast
    ring

theorem fan_sum (r : ℕ) : 3*(∑ i ∈ range r, (i:ℝ)*(i+1)) = (r:ℝ)^3-r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ, mul_add, ih]
    push_cast
    ring

theorem triangle (r i : ℝ) :
    (i+1)*(i*(r-i))-i*((i+1)*(r-(i+1)))=i*(i+1) := by ring

def gain (a b c : ℝ) : ℝ := b*(5*a*c-a^2-a*b-b*c-c^2)

theorem balanced (j : ℝ) (hj : 1 ≤ j) :
    (3*j)^3 ≤ 64*gain j j j ∧
    (3*j+1)^3 ≤ 64*gain j j (j+1) ∧
    (3*j+2)^3 ≤ 64*gain (j+1) j (j+1) := by
  unfold gain
  have a : 0 ≤ j-1 := by linarith
  have b : 0 ≤ (j-1)^3 := by positivity
  constructor
  · nlinarith [show 0 ≤ j^3 by positivity]
  constructor <;> nlinarith [sq_nonneg (j-1)]

theorem normalization (a b c k : ℝ) (hk : k ≠ 0) :
    gain (a/k) (b/k) (c/k) = gain a b c / k^3 := by
  unfold gain
  field_simp

theorem recovered (a b c k : ℝ) (h : a+b+c=1) :
    -(8:ℝ)/3-4*(a^3+b^3+c^3)/3+
    4*((a^3-a*k)+(b^3-b*k)+(c^3-c*k))/3 = -8/3-4*k/3 := by
  linear_combination (-4*k/3)*h

theorem quarter (x : ℝ) : 1/100*x-x^2/4 ≤ 1/10000 := by
  nlinarith [sq_nonneg (x/2-1/100)]

theorem projection (r t : ℝ) : 1/20*t*r-r^2/4 ≤ t^2/400 := by
  nlinarith [sq_nonneg (r/2-t/20)]

theorem separation (T A B y : ℝ) (ht : 0 < T)
    (hy : 1/64 ≤ y) (ha : A ≥ B+(y-1/200)*T) :
    B + T/100 < A := by
  nlinarith [mul_le_mul_of_nonneg_right hy ht.le]

end DiscreteGeometry.Subdivide
