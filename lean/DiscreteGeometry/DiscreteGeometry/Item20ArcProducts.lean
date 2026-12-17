import Mathlib

namespace DiscreteGeometry.ArcProducts
set_option autoImplicit false

variable {ι κ : Type} [Fintype ι] [Fintype κ]

def linear (a D : ι → ℝ) := ∑ i, a i * D i

def eval (Q : ι → ι → ℝ) (D : ι → ℝ) := ∑ i, ∑ j, Q i j * (D i * D j)

theorem outer (a b D : ι → ℝ) :
    eval (fun i j => a i * b j) D = linear a D * linear b D := by
  unfold eval linear
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem strict_arc (a c s D : ι → ℝ) (M : ℝ)
    (ha : 0 < linear a D) (hs : linear s D ≤ M) (hc : M < linear c D) :
    0 < eval (fun i j => a i * (c j - s j)) D := by
  rw [outer a (fun j => c j - s j)]
  apply mul_pos ha
  unfold linear at *
  simp only [sub_mul, Finset.sum_sub_distrib]
  exact sub_pos.mpr (hs.trans_lt hc)

theorem cancellation (Q : ι → ι → ℝ) (D : ι → ℝ)
    (h : ∀ i j, Q i j + Q j i = 0) : eval Q D = 0 := by
  have eq : eval Q D = -eval Q D := by
    unfold eval
    conv_lhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [eq_neg_of_add_eq_zero_left (h j i), neg_mul, mul_comm (D j)]
  linarith

theorem aggregate (w : κ → ℝ) (Q : κ → ι → ι → ℝ) (D : ι → ℝ) :
    eval (fun i j => ∑ k, w k * Q k i j) D = ∑ k, w k * eval (Q k) D := by
  unfold eval
  simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm (f := fun k i => ∑ j, w k * (Q k i j * (D i * D j)))]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_comm

theorem impossible (w : κ → ℝ) (Q : κ → ι → ι → ℝ) (D : ι → ℝ)
    (hc : ∀ i j, (∑ k, w k * Q k i j) + (∑ k, w k * Q k j i) = 0)
    (hn : ∀ k, 0 ≤ w k * eval (Q k) D)
    (hp : ∃ k, 0 < w k * eval (Q k) D) : False := by
  obtain ⟨k, hk⟩ := hp
  have pos := Finset.sum_pos' (s := Finset.univ) (f := fun j => w j * eval (Q j) D)
    (fun j _ => hn j) ⟨k, Finset.mem_univ _, hk⟩
  rw [← aggregate] at pos
  exact pos.ne' (cancellation _ D hc)

end DiscreteGeometry.ArcProducts
