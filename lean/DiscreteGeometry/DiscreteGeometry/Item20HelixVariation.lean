import Mathlib

namespace DiscreteGeometry.HelixVariation

/-- Strict loss in squared norm for a nonempty omitted set of normals. -/
theorem loss (H A D W : ℝ) (e : A^2 = H^2+D^2-W)
    (h : D^2 < W) (hp : 0 ≤ H) : A < H := by
  nlinarith

/-- Combine the estimates on the two tails by weighted Cauchy. -/
theorem tails (x y A B : ℝ) (h : 0 < A+B)
    (hx : 25*x^2 ≤ 8*A) (hy : 5*y^2 ≤ 3*B) :
    (x+y)^2 < A+B := by
  nlinarith [sq_nonneg (15*x-8*y)]

theorem early (t m w : ℝ) (hm : m^2 ≤ 3*t^4/8)
    (hw : 24*t^4/25 ≤ w) : 5*m^2 ≤ 2*w := by
  nlinarith [pow_nonneg (sq_nonneg t) 2]

theorem late (p d t : ℝ) (hp : 0 ≤ p)
    (h : 2*(1-Real.cos d)+(2*p-d)*Real.sin d ≥ 5*p*d/3)
    (he : t = 4*p*(2*(1-Real.cos d)+(2*p-d)*Real.sin d)) :
    20*p^2*d ≤ 3*t := by
  rw [he]
  nlinarith [mul_le_mul_of_nonneg_left h hp]

theorem short (l L m w : ℝ) (hl : 0 < l) (hu : l ≤ L) (h : L*m^2 < w) :
    (l*m)^2 < l*w := by
  rw [mul_pow, sq l,mul_assoc]
  exact mul_lt_mul_of_pos_left ((mul_le_mul_of_nonneg_right hu (sq_nonneg m)).trans_lt h) hl

theorem box (W N R X : ℝ) (hn : 0 ≤ N) (hr : N ≤ R) (hw : W ≤ X)
    (h : R^2 < W) : N^2 < X := by
  nlinarith

theorem tangent (p c s : ℝ) (h : c^2+s^2=1) :
    2*p^2*s^2+2*p^2*c^2+p^2 = 3*p^2 := by
  linear_combination 2*p^2*h

theorem normalize (V L dV dL k : ℝ) (hl : 0 < L) (hv : 3*V=k*L)
    (hd : dV ≤ k*dL) : (L*dV-3*V*dL)/L^4 ≤ 0 := by
  apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
  rw [hv]
  nlinarith [mul_le_mul_of_nonneg_left hd hl.le]

end DiscreteGeometry.HelixVariation
