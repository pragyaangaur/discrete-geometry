import Mathlib

namespace DiscreteGeometry.Rounding

/-- The cost of lowering a grid representative by any positive number of steps. -/
theorem grid (h u a : ℝ) (hu : -1 ≤ u) (hv : u ≤ 1-a)
    (hh : h ≤ -1 ∨ h = 0 ∨ 1 ≤ h) :
    a*(|h|-h) ≤ 2*(h*(u+h)) := by
  rcases hh with hn|hz|hp
  · rw [abs_of_nonpos (by linarith : h ≤ 0)]
    nlinarith [mul_nonneg (show 0 ≤ -h by linarith) (show 0 ≤ -(u+h)-a by linarith)]
  · simp [hz]
  · rw [abs_of_pos (by linarith : 0 < h)]
    nlinarith [mul_nonneg (show 0 ≤ h by linarith) (show 0 ≤ u+h by linarith)]

theorem grid_sum {ι : Type*} [Fintype ι] (h u : ι → ℝ) (a : ℝ)
    (hu : ∀ i, -1 ≤ u i) (hv : ∀ i, u i ≤ 1-a)
    (hh : ∀ i, h i ≤ -1 ∨ h i = 0 ∨ 1 ≤ h i) :
    a*((∑ i, |h i|)-(∑ i, h i)) ≤ 2*(∑ i, h i*(u i+h i)) := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => grid _ _ _ (hu i) (hv i) (hh i)

/-- Summation by parts with a centered periodic primitive. -/
theorem discrepancy (D a b c u v : ℝ)
    (ha : |a| ≤ D/2) (hb : |b| ≤ D/2) (hc : |c| ≤ D)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hv : 0 ≤ v) (hv' : v ≤ 1)
    :
    |a*u-b*v+c| ≤ 2*D := by
  have bound : |a*u-b*v| ≤ D := by
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hv]
    nlinarith [mul_le_mul_of_nonneg_left hu' (abs_nonneg a),
      mul_le_mul_of_nonneg_left hv' (abs_nonneg b)]
  apply (abs_add_le _ _).trans
  linarith

theorem margin (g D e : ℝ) (hd : 0 ≤ D) (hg : 13*D+16 ≤ g)
    (he : 0.63*e ≤ 2*D+2+0.03) :
    e < (g-1)/4 := by linarith

theorem rounding (g r L B e loss : ℝ)
    (hg : 1 ≤ g) (hr : 0 ≤ r) (hu : r ≤ (g+1)/4)
    (hl : r ≤ L) (hb : g*(L-r) ≤ 2*B)
    (he : e < (g-1)/4)
    (h : B+g*r/2-r^2-e*L ≤ loss)
    (hm : loss ≤ 0) : L = 0 := by
  by_contra hn
  have hL : 0 < L := lt_of_le_of_ne (hr.trans hl) (Ne.symm hn)
  nlinarith [mul_lt_mul_of_pos_right he hL, mul_le_mul_of_nonneg_right hu hr,
    mul_nonneg (show 0 ≤ g+1 by linarith) (sub_nonneg.mpr hl)]

theorem complete_class {ι : Type*} (p : ι → Prop) (R : ι → ι)
    (same : ι → ι → Prop)
    (full : ∀ i j, p i → same i j → p j)
    (disjoint : ∀ i, p i → ¬ p (R i))
    (paired : ∀ i, p i → ∃ j, same i j ∧ p (R j)) : ∀ i, ¬ p i := by
  intro i hi
  obtain ⟨j, hij, hj⟩ := paired i hi
  exact disjoint j (full i j hi hij) hj

end DiscreteGeometry.Rounding
