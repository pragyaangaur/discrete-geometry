import Mathlib

namespace DiscreteGeometry.Oscillation

/-- The two integrated logarithmic derivative identities determine the moment. -/
theorem circular (m S Q : ℝ) (ha : 2*S=m+Q)
    (hb : 3*Q-S=m*(m+1)) : S=m*(m+4)/5 := by
  nlinarith

theorem cot_pair (a b : ℝ) (h : a ≠ b) :
    (a-b)*((a*b+1)/(b-a)) = -1-a*b := by
  field_simp
  ring

theorem frequencies (d p : ℝ) :
    p^4*(d^2-1)*(3*d^2-7)/15-(p^2*(d^2-1)/3)^2 =
    4*p^4*(d^2-1)*(d^2-4)/45 := by ring

theorem ratio (d p : ℝ) (hd : 3 ≤ d) (hp : 0 < p) :
    (p^2*(d^2-1)/3)*(2*p)^2*((d-2)*(d-2+4)/5) /
    (4*p^4*(d^2-1)*(d^2-4)/45) = 3 := by
  have h1 : 0 < d^2-1 := by nlinarith
  have h2 : 0 < d^2-4 := by nlinarith
  field_simp
  ring

theorem triangle (C a : ℝ) (hc : 0 < C) :
    2*(a*(a/C)-C*(a/C)^2/2)=a^2/C := by
  field_simp
  ring

theorem average (x : ℝ) : (max x 0)^2+(max (-x) 0)^2=x^2 := by
  rcases le_total 0 x with h|h
  · rw [max_eq_left h,max_eq_right (by linarith : -x ≤ 0)]
    ring
  · rw [max_eq_right h,max_eq_left (by linarith : 0 ≤ -x)]
    ring

theorem gain (I J C d B u v : ℝ)
    (h1 : 2*C=d*u*B) (h2 : 2*(I-J)=C*v) (h3 : u*v=3) :
    I-J=3*d*B/4 := by
  linear_combination v/4*h1+1/2*h2+d*B/4*h3

theorem comparison (d B : ℝ) (hd : 0 < d) (hB : 0 < B) :
    0 < 3*d*B/4-d*B/4 ∧ -d*B/4 < 0 := by
  constructor <;> nlinarith [mul_pos hd hB]

end DiscreteGeometry.Oscillation
