import Mathlib

namespace DiscreteGeometry.Octagon

theorem transfer {ι κ α : Type*} [Fintype ι] [Fintype κ] [Fintype α]
    (w : ι → ℝ) (v : κ → ℝ) (c D : α → ℝ) (templates : ι → α → ℝ)
    (rows : κ → α → ℝ) (B : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, 0 ≤ v i) (hs : 0 < ∑ i, w i)
    (ht : ∀ i, ∑ k, templates i k*D k ≤ B)
    (hr : ∀ j, 0 ≤ ∑ k, rows j k*D k)
    (eq : ∀ k, (∑ i, w i)*c k =
       (∑ i, w i*templates i k)-(∑ j, v j*rows j k)) :
    ∑ k, c k*D k ≤ B := by
  apply le_of_mul_le_mul_left _ hs
  rw [Finset.mul_sum, Finset.sum_mul]
  simp_rw [← mul_assoc, eq, sub_mul, Finset.sum_mul]
  rw [Finset.sum_sub_distrib, Finset.sum_comm, Finset.sum_comm
      (f := fun (k : α) (j : κ) => v j * rows j k * D k)]
  simp_rw [mul_assoc, ← Finset.mul_sum]
  exact sub_le_self _ (Finset.sum_nonneg fun j _ => mul_nonneg (hv j) (hr j)) |>.trans
    (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ht i) (hw i))

theorem triangle (a b c x y z : ℝ) :
    (a+b+c)*(x+y+z)-a*x-a*y-a*z-b*x-b*y-b*z=c*(x+y+z) := by ring

theorem left (p q : ℝ) : |p| ≤ (|p|+|q|+|p+q|)/2 := by
  have h := abs_sub (p+q) q
  rw [add_sub_cancel_right] at h
  linarith

theorem right (p q : ℝ) : |q| ≤ (|p|+|q|+|p+q|)/2 := by
  have h := abs_sub (p+q) p
  rw [add_sub_cancel_left] at h
  linarith

theorem both (p q : ℝ) : |p+q| ≤ (|p|+|q|+|p+q|)/2 := by
  linarith [abs_add_le p q]

theorem count : 2436-2147-28=261 ∧ 2*133-5=261 := by decide

end DiscreteGeometry.Octagon
