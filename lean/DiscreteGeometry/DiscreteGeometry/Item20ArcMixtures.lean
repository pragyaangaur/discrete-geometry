import Mathlib

namespace DiscreteGeometry.ArcMixtures
set_option autoImplicit false

theorem evaluate {ι κ : Type} [Fintype ι] [Fintype κ]
    (w : ι → ℝ) (s : ι → κ → ℝ) (c D : κ → ℝ)
    (h : ∀ j, (∑ i, w i) * c j = ∑ i, w i * s i j) :
    (∑ i, w i) * (∑ j, c j * D j) = ∑ i, w i * (∑ j, s i j * D j) := by
  simp_rw [Finset.mul_sum, ← mul_assoc, h, Finset.sum_mul]
  exact Finset.sum_comm

theorem bound {ι κ : Type} [Fintype ι] [Fintype κ]
    (w : ι → ℝ) (s : ι → κ → ℝ) (c D : κ → ℝ) (M : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hp : 0 < ∑ i, w i)
    (h : ∀ j, (∑ i, w i) * c j = ∑ i, w i * s i j)
    (hs : ∀ i, ∑ j, s i j * D j ≤ M) :
    ∑ j, c j * D j ≤ M := by
  apply le_of_mul_le_mul_left _ hp
  rw [evaluate w s c D h, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hs i) (hw i)

theorem forced {ι : Type} [Fintype ι] (w s : ι → ℝ)
    (hw : ∀ i, 0 < w i) (hs : ∀ i, s i ≤ 1)
    (h : ∑ i, w i * s i = ∑ i, w i) (i : ι) : s i = 1 := by
  by_contra hn
  have lt := Finset.sum_lt_sum (s := Finset.univ) (f := fun j => w j * s j)
    (g := w) (fun j _ => mul_le_of_le_one_right (hw j).le (hs j))
    ⟨i, Finset.mem_univ _, mul_lt_of_lt_one_right (hw i) (lt_of_le_of_ne (hs i) hn)⟩
  exact lt.ne h

end DiscreteGeometry.ArcMixtures
