import Mathlib

namespace DiscreteGeometry.Hausdorff

theorem twoEnds {ι : Type*} (a b c : ι) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (endpoint : ι → Bool) :
    ∃ i j, i ≠ j ∧ endpoint i = endpoint j := by
  by_cases h : endpoint a = endpoint b
  · exact ⟨a,b,hab,h⟩
  by_cases k : endpoint a = endpoint c
  · exact ⟨a,c,hac,k⟩
  exact ⟨b,c,hbc,by cases ha : endpoint a <;> cases hb : endpoint b <;>
    cases hc : endpoint c <;> simp_all⟩

theorem mass (a b t : ℝ) (ht : 0 < t) (ha : t ≤ a) (hb : t ≤ b)
    (h : a+b ≤ t) : False := by linarith

theorem interior (k p r : ℝ) (hk : 0 < k) (hr : 0 < r)
    (hp : 2-2*p ≥ r^2) : k*p < k := by
  apply (mul_lt_of_lt_one_right hk)
  nlinarith [sq_pos_of_pos hr]

theorem prune (n : ℕ) (hn : 3 ≤ n) (t : ℝ) (ht : 0 ≤ t) :
    (n : ℝ)*t ≤ 3*((n : ℝ)-2)*t := by
  have h : (3 : ℝ) ≤ n := by exact_mod_cast hn
  exact mul_le_mul_of_nonneg_right (by linarith) ht

/-- Cubic benchmark for retained length after removing a short part. -/
theorem trimming (B k c l r a v : ℝ)
    (hb : 0 < B) (hk : k = 3*B*l^2)
    (hr : 0 ≤ r) (hs : 6*B*l*r ≤ c)
    (hv : v ≤ B*(l-r)^3-a+(k-c)*r) :
    v ≤ B*l^3-a-c*r/2 := by
  rw [hk] at hv
  nlinarith [mul_le_mul_of_nonneg_right hs hr,mul_nonneg hb.le (pow_nonneg hr 3)]

theorem distance (x y r : ℝ) (hx : 0 ≤ x) (he : x ≤ y+2*r)
    (hr : 0 ≤ r) (hs : r ≤ 1) : x^2 ≤ 2*y^2+8*r := by
  nlinarith [sq_nonneg (y-2*r)]

theorem compactGap (x y r c a : ℝ) (h : x^2 ≤ 2*y^2+8*r)
    (hc : 0 ≤ c) (ha : c*y^2+4*c*r ≤ a) :
    c*x^2/2 ≤ a := by
  nlinarith [mul_le_mul_of_nonneg_left h hc]

end DiscreteGeometry.Hausdorff
