import Mathlib.Tactic

namespace DiscreteGeometry.Roofs

/-- Normalized excess of a roof on a two by two column, before deletions. -/
def cost (a b c d : ℤ) :=
  6 * max (max a b) (max c d) +
  3 * (max a b + max c d + max a c + max b d) +
  max (a+d) (b+c) - 5 * (a+b+c+d)

def feasible (n m : ℤ) : Prop :=
  ∃ a b c d H j : ℤ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧
    2 ≤ H ∧ 0 ≤ j ∧ j ≤ 3*(H-2) ∧
    n = 4*H+a+b+c+d-j ∧ m = cost a b c d + 6*j

private theorem lift_roof (n s k a b c d j : ℤ) (hn : 144 ≤ n)
    (hk : 0 ≤ k ∧ k ≤ 7)
    (ha : 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧ a+b+c+d ≤ 10)
    (hj : 0 ≤ j ∧ j ≤ 3) (hm : cost a b c d + 6*j = s)
    (hr : (n+k)%4 = (a+b+c+d-j)%4) :
    feasible n (s+6*k) := by
  refine ⟨a,b,c,d,(n+k+j-(a+b+c+d))/4,j+k,?_⟩
  omega

set_option maxHeartbeats 2000000 in
theorem roof_classes (n s k : ℤ) (hn : 144 ≤ n) (hk : 0 ≤ k ∧ k ≤ 7)
    (hs : s = 20 ∨ s = 23 ∨ s = 25) : feasible n (s+6*k) := by
  have hr : (n+k)%4 = 0 ∨ (n+k)%4 = 1 ∨ (n+k)%4 = 2 ∨ (n+k)%4 = 3 := by omega
  rcases hs with rfl | rfl | rfl <;> rcases hr with hr | hr | hr | hr
  · exact lift_roof n 20 k 2 0 0 2 0 hn hk (by decide) (by decide) (by decide) hr
  · exact lift_roof n 20 k 0 0 2 3 0 hn hk (by decide) (by decide) (by decide) hr
  · exact lift_roof n 20 k 0 0 1 2 1 hn hk (by decide) (by decide) (by decide) hr
  · exact lift_roof n 20 k 0 0 0 1 2 hn hk (by decide) (by decide) (by decide) hr
  · exact lift_roof n 23 k 1 0 1 1 3 hn hk (by decide) (by decide) (by decide) hr
  · exact lift_roof n 23 k 1 0 4 4 0 hn hk (by decide) (by decide) (by decide) hr
  · exact lift_roof n 23 k 2 0 1 3 0 hn hk (by decide) (by decide) (by decide) hr
  · exact lift_roof n 23 k 1 0 2 2 2 hn hk (by decide) (by decide) (by decide) hr
  · exact lift_roof n 25 k 1 0 3 4 0 hn hk (by decide) (by decide) (by decide) hr
  · exact lift_roof n 25 k 1 0 2 3 1 hn hk (by decide) (by decide) (by decide) hr
  · exact lift_roof n 25 k 1 0 1 2 2 hn hk (by decide) (by decide) (by decide) hr
  · exact lift_roof n 25 k 3 0 1 3 0 hn hk (by decide) (by decide) (by decide) hr

end DiscreteGeometry.Roofs
