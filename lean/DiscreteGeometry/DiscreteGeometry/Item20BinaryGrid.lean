import Mathlib

namespace DiscreteGeometry.BinaryGrid

theorem budget (n m h q c : ℝ) (hn : n*h=1)
    (hq : q=h*(1-c*m*h^3)) :
    m*(q+c*h^3)+(n-m)*q=1 := by
  rw [hq]
  linear_combination (1-c*m*h^3)*hn

theorem shift (i j m h c : ℝ) (hi : 0 ≤ i*h) (hu : i*h ≤ 1)
    (hj : 0 ≤ j) (hm : j ≤ m) (hc : 0 ≤ c) (hh : 0 ≤ h) :
    |i*(h*(1-c*m*h^3))+j*c*h^3-i*h| ≤ c*m*h^3 := by
  rw [abs_le]
  have hp : 0 ≤ m := hj.trans hm
  constructor
  · linarith only [mul_nonneg hj (show 0 ≤ c*h^3 by positivity),
      mul_le_mul_of_nonneg_right hu (show 0 ≤ c*m*h^3 by positivity)]
  · linarith only [mul_nonneg hi (show 0 ≤ c*m*h^3 by positivity),
      mul_le_mul_of_nonneg_right hm (show 0 ≤ c*h^3 by positivity)]

theorem short_step (J r m n : ℝ) (hj : 0 < J) (hr : 0 < r)
    (hn : 0 < n) (_hm : 0 < m) (h : J*n^2 ≤ r*m) :
    1/(n*r) ≤ m/(J*n^3) := by
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left h hn.le]

theorem labels (n m r : ℕ) (h : m ≤ n) :
    m*r+(n-m)*r=n*r := by rw [← Nat.add_mul, Nat.add_sub_of_le h]

theorem chord_variance {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (u v : V) (ε M : ℝ) (h : ‖u-v‖ ≤ ε) (hM : ‖u‖+‖v‖ ≤ M) :
    |‖u‖^2-‖v‖^2| ≤ ε*M := by
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (show 0 ≤ ‖u‖+‖v‖ by positivity)]
  rw [mul_comm (‖u‖+‖v‖)]
  exact mul_le_mul ((abs_norm_sub_norm_le u v).trans h) hM (by positivity)
    ((norm_nonneg _).trans h)

theorem penalty_gap (K : ℝ) (h : K^2 < 8*Real.pi^2/3) :
    3*(K^2/12-K^2/24) < Real.pi^2/3 := by linarith

theorem cubic_gain (x : ℝ) (hx : 0 ≤ x) (hu : x < 1) :
    1+3*x ≤ ((1-x)⁻¹)^3 := by
  have h : 1+x ≤ (1-x)⁻¹ := by
    rw [← one_div, le_div_iff₀ (by linarith : 0 < 1-x)]
    nlinarith [sq_nonneg x]
  have hh : 0 ≤ x^3 := by positivity
  have he : 1+3*x ≤ (1+x)^3 := by nlinarith [sq_nonneg x]
  exact he.trans (pow_le_pow_left₀ (by positivity) h _)

theorem combine (M W S E c x : ℝ)
    (hx : 0 < x)
    (hw : M-(6*M*c+E)*x ≤ W) (hg : (1+3*c*x)*W ≤ S)
    (hc : 0 ≤ c) :
    M-(3*M*c+E+3*c*(6*M*c+E)*x)*x ≤ S := by
  nlinarith [mul_le_mul_of_nonneg_left hw (show 0 ≤ 1+3*c*x by positivity)]

end DiscreteGeometry.BinaryGrid
