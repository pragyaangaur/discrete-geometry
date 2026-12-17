import Mathlib

namespace DiscreteGeometry.FreeEnds

theorem split (p q u v : ℝ) :
    max (p+q-u-v) 0 ≤ max (p-v) 0 + max (q-u) 0 := by
  apply max_le
  · linarith [le_max_left (p-v) 0,le_max_left (q-u) 0]
  · exact add_nonneg (le_max_right _ _) (le_max_right _ _)

theorem triangle (a k : ℝ) (hk : 0 < k) :
    a*(a/k)-k*(a/k)^2/2=a^2/(2*k) := by
  field_simp
  ring

/-- Combine the two individual chord gaps with the mixed area. -/
theorem threeQuarters (k D M C G A : ℝ) (hk : 0 < k)
    (hc : 2*k*D ≤ C) (hg : G+C ≤ A)
    (hm : 2*k*M ≤ G) (hd : 4*k*D ≤ A) :
    2*D+M ≤ 3*A/(4*k) := by
  apply (le_div_iff₀ (by positivity : 0 < 4*k)).mpr
  nlinarith

theorem axialShift (t y u a : ℝ)
    (h : a*t = -y) : u*y + a*(u*t)=0 := by
  linear_combination u*h

theorem shortContact (s t a b C : ℝ) (hs : 0 ≤ s)
    (ht : 0 < t) (hc : 0 < C) (h : b^2 ≤ a^2*s) :
    b-C*s*t^2 ≤ a^2/(4*C*t^2) := by
  apply (le_div_iff₀ (by positivity : 0 < 4*C*t^2)).mpr
  by_cases hz : s = 0
  · subst s
    have : b = 0 := by nlinarith
    rw [this]
    nlinarith [sq_nonneg a]
  apply (mul_le_mul_iff_of_pos_right (lt_of_le_of_ne hs (Ne.symm hz))).mp
  nlinarith [sq_nonneg (b-2*C*s*t^2)]

theorem longContact (t a b C : ℝ) (ht : 0 < t) (hc : 0 < C) :
    a*b-C*t*b^2 ≤ a^2/(4*C*t) := by
  apply (le_div_iff₀ (by positivity : 0 < 4*C*t)).mpr
  nlinarith [sq_nonneg (a-2*C*t*b)]

theorem normalGap (L Q A : ℝ) (h : A ≥ L/3) (hl : 0 ≤ L)
    (hq : 0 ≤ Q) (he : Q+A/4 ≤ 0) : Q = 0 ∧ L = 0 := by
  constructor <;> linarith

end DiscreteGeometry.FreeEnds
