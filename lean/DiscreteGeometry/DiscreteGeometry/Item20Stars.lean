import Mathlib

namespace DiscreteGeometry.Stars

theorem charge {ι : Type*} [Fintype ι] (a b : ι → ℝ)
    (h : ∀ i, b i = 0 ∨ b i = a i) :
    ∑ i, b i ≤ ∑ i, max (a i) 0 := by
  apply Finset.sum_le_sum
  intro i _
  rcases h i with h | h
  · rw [h]; exact le_max_right _ _
  · rw [h]; exact le_max_left _ _

theorem budget (k p D : ℝ) (hp : 0 < p) (hk : 0 < k)
    (hd : 0 ≤ D) (helix : 1 ≤ 3*(p*k)^2)
    (h : p*k*D ≤ 2/3) : 3*D^2 ≤ 4 := by
  have h1 := pow_le_pow_left₀ (show 0 ≤ p*k*D by positivity) h 2
  rw [mul_pow] at h1
  nlinarith [mul_le_mul_of_nonneg_right helix (sq_nonneg D)]

theorem separation (x D : ℝ) (h : 3*D^2 ≤ 4) (he : D^2 = 2-2*x) :
    1/3 ≤ x := by linarith

theorem bisector (a b c d s t q : ℝ) (ha : 1/3 ≤ a) (hb : 1/3 ≤ b)
    (hc : 1/3 ≤ c) (hd : 1/2 ≤ d) (hs : 0 < s) (ht : 0 < t)
    (hs' : s ≤ 2) (ht' : t ≤ 2) (he : s*t*q = a+b+c+d) :
    3/8 ≤ q := by
  by_contra! h
  have hst := mul_le_mul hs' ht' ht.le (by norm_num : (0:ℝ) ≤ 2)
  nlinarith [mul_lt_mul_of_pos_left h (mul_pos hs ht)]

theorem adjacency (D s : ℝ) (hd : D^2 ≤ 4/3)
    (he : D^2 = 1+s) : s ≤ 1/3 := by linarith

theorem two_caps (x y a b : ℝ) (hx : 0 < x) (hy : 0 < y)
    (ha : 0 < a) (hb : 0 < b)
    (h : ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ 0 ≤ (1-r)*x-r*a ∧ 0 ≤ r*y-(1-r)*b) :
    a*b ≤ x*y := by
  obtain ⟨r, hr, hr', h₁, h₂⟩ := h
  have hp : 0 < r := by
    by_contra! he
    have : r = 0 := le_antisymm he hr
    subst r
    linarith
  apply le_of_mul_le_mul_left _ hp
  nlinarith [mul_le_mul_of_nonneg_right h₁ hb.le,
    mul_le_mul_of_nonneg_right h₂ hx.le]

end DiscreteGeometry.Stars
