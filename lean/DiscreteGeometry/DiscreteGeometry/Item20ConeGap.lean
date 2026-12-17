import Mathlib

namespace DiscreteGeometry.ConeGap

/-- Completion of the square on an interval bridged by a chord. -/
theorem obstacle (a b k M : ℝ) (hk : 0 < k)
    (h : k*M ≤ a*b-b^2) : M ≤ a^2/(4*k) := by
  apply (le_div_iff₀ (by positivity : 0 < 4*k)).mpr
  nlinarith [sq_nonneg (a-2*b)]

/-- Integral version with the Cauchy inequality as input. -/
theorem integrated (A B C k M : ℝ) (hk : 0 < k) (hb : 0 ≤ B)
    (h : k*M ≤ C-B) (hc : C^2 ≤ A*B) (ha : 0 ≤ A) : M ≤ A/(4*k) := by
  apply (le_div_iff₀ (by positivity : 0 < 4*k)).mpr
  have h1 : 4*C ≤ A+4*B := by
    by_contra! he
    have : 0 ≤ 4*C+(A+4*B) := by linarith
    nlinarith [mul_nonneg (show 0 ≤ 4*C-(A+4*B) by linarith) this,
      sq_nonneg (A-4*B)]
  nlinarith

theorem twoCones (p q c u v : ℝ) (hp : 0 < p) (hq : 0 < q) :
    (p*v-c*u)^2/p+(q*v+c*u)^2/q =
      (p+q)*(v^2+c^2/(p*q)*u^2) := by
  field_simp
  ring

theorem ratio (p q c : ℝ) (hp : 0 < p) (hq : 0 < q)
    (h : 2*c^2 ≤ p*q) : c^2/(p*q) ≤ 1/2 := by
  exact (div_le_iff₀ (mul_pos hp hq)).mpr (by linarith)

theorem quarter (R u v : ℝ) (h : R ≤ 1/2) :
    (v^2+R*u^2)/2 ≤ (3/4)*(v^2+u^2/3) := by
  nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg u),sq_nonneg v]

theorem rotating (x y a b : ℝ) :
    (b+x)^2+(a-y)^2/3-(x*(b+x)-y*(a-y)) =
    b^2-y^2+(a-y)^2/3+(x*b+y*a) := by ring

theorem low (D Y U m : ℝ) (h : 0 ≤ D-Y+m) (hu : 0 ≤ U) (hm : 0 ≤ m) :
    0 ≤ D-Y+U/3+4*m/3 := by
  linarith

theorem separation (Q A B : ℝ) (hq : 0 ≤ Q)
    (hs : 0 < Q+A) (h : B ≤ 3*A/4) : B < Q+A := by
  linarith

end DiscreteGeometry.ConeGap
