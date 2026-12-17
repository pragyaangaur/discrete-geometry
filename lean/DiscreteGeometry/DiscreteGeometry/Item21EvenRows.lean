import DiscreteGeometry.Item21ExactRows

/-! Exact stagger in the even case. An explicit Bezout certificate suffices
to divide by the determinant. The residue obstruction works in any field. -/
namespace DiscreteGeometry.ExactRows
open Finset

variable {R : Subring ℂ} {w : ℂ}

theorem order_step (hw : w ∈ R) (p m : ℕ)
    (h1 : (w^m)^p=1) (h2 : w^m ≠ 1) : Step R w (p : ℂ) := by
  have aux : ∀ n : ℕ, Step R w (∑ i ∈ range n, (1-(w^m)^i)) := by
    intro n
    induction n with
    | zero => exact ⟨0,R.zero_mem,by simp⟩
    | succ n ih =>
      rw [sum_range_succ, ← pow_mul]
      exact ih.add (power_gap hw _)
  have hsum : ∑ i ∈ range p, (w^m)^i = 0 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr h2)
    rw [geom_sum_mul,h1,sub_self,zero_mul]
  simpa [sum_sub_distrib,hsum] using aux p

theorem bezout_step (hw : w ∈ R) (p q i j : ℕ) (a b : ℤ)
    (hp : (w^i)^p=1) (hp' : w^i ≠ 1) (hq : (w^j)^q=1) (hq' : w^j ≠ 1)
    (hab : a*p+b*q=1) : Step R w 1 := by
  have h : (a:ℂ)*p+(b:ℂ)*q=1 := by exact_mod_cast hab
  rw [← h]
  exact ((order_step hw p i hp hp').scale (by simp : (a:ℂ) ∈ R)).add
    ((order_step hw q j hq hq').scale (by simp : (b:ℂ) ∈ R))

theorem even_shift {z r s : ℂ} (hz : z ∈ R) (h : Step R (z^2) 1)
    (h1 : r+s=1) (h2 : r+z^2*s=2*z) : r ∈ R ∧ s ∈ R := by
  obtain ⟨u,hu,he⟩ := h
  have eq : s=u*(1-2*z) := by
    linear_combination s*he + u*h1 - u*h2
  have hs : s ∈ R := eq.symm ▸ R.mul_mem hu (R.sub_mem R.one_mem
    (R.mul_mem (by simp) hz))
  exact ⟨(show r=1-s by linear_combination h1).symm ▸ R.sub_mem R.one_mem hs,hs⟩

theorem even_obstruction {F : Type*} [Field F] (z r s : F)
    (ht : (3:F) ≠ 0) (hz : z^2=1)
    (h1 : r+s=1) (h2 : r+z^2*s=2*z) : False := by
  rw [hz,one_mul,h1] at h2
  apply ht
  linear_combination -(1+2*z)*h2 - 4*hz

end DiscreteGeometry.ExactRows
