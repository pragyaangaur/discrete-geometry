import Mathlib

namespace DiscreteGeometry.OutlierSupplement

-- One charged step per corner, after relabelling by its index in the list.
theorem excess_bound {ι : Type*} (s : Finset ι) (c l : ι → ℝ) (q t : ℝ)
    (hc : ∀ i ∈ s, 0 ≤ c i) (ht : ∀ i ∈ s, c i ≤ t) :
    ∑ i ∈ s, c i * l i ≤ q * (∑ i ∈ s, c i) +
        t * ∑ i ∈ s, max (l i - q) 0 := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  have h := mul_le_mul_of_nonneg_left (le_max_left (l i - q) 0) (hc i hi)
  have k := mul_le_mul_of_nonneg_right (ht i hi) (le_max_right (l i - q) 0)
  nlinarith

-- h = 1/u, q = 1/v, excess budget = 1/w. Use unadjusted costs even for 11.
def test (r b c t u v w : ℕ) : Bool :=
  let L := r*b*u
  let D := L - 2*10^14
  decide (2*10^14 < L ∧ 0 < r ∧ r < 10^9 ∧ 0 < u ∧ u ≤ v ∧ 0 < w ∧
    L*t < D*10^6 ∧
    10^9*L*(c*w+t*v) ≤ (10^9-r)*D*10^6*v*w)

theorem six : test 999822372 1063 198563 7021 300 5000 300 = true := by decide +kernel
theorem seven : test 998348147 1666 425625 13347 180 1000 110 = true := by decide +kernel
theorem ten : test 998190059 2272 1284863 35024 200 2000 100 = true := by decide +kernel
theorem eleven : test 999966280 2000 1596027 42300 3000 100000 3000 = true := by decide +kernel

#print axioms excess_bound
#print axioms six
#print axioms seven
#print axioms ten
#print axioms eleven
end DiscreteGeometry.OutlierSupplement
