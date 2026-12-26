import FiniteGeometry.CrossIntersectingLines

open Finset
namespace FiniteGeometry.KneserIncidence

variable {α : Type*} [Fintype α] [DecidableEq α]

def degree (F : Finset (Finset α)) (p : α) : ℕ :=
  (F.filter (fun A => p ∈ A)).card

theorem degree_sum (F : Finset (Finset α)) (h : ∀ A ∈ F, A.card = 7) :
    (∑ p : α, degree F p) = 7 * F.card := by
  classical
  have hf : ∀ p : α, degree F p = ∑ A ∈ F, if p ∈ A then 1 else 0 := by
    intro p
    simp [degree,Finset.sum_boole]
  simp only [hf]
  rw [Finset.sum_comm]
  have he : ∀ A ∈ F, (∑ p : α, if p ∈ A then 1 else 0) = 7 := by
    intro A hA
    rw [Finset.sum_boole]
    simpa using h A hA
  rw [Finset.sum_congr rfl he]
  simp [Nat.mul_comm]

theorem degree_square_sum (F : Finset (Finset α)) :
    (∑ p : α, degree F p ^ 2) = ∑ A ∈ F, ∑ B ∈ F, (A ∩ B).card := by
  classical
  have hf : ∀ p : α, degree F p = ∑ A ∈ F, if p ∈ A then 1 else 0 := by
    intro p
    simp [degree,Finset.sum_boole]
  calc
    _ = ∑ p : α, ∑ A ∈ F, ∑ B ∈ F,
      (if p ∈ A then 1 else 0) * (if p ∈ B then 1 else 0) := by
        apply sum_congr rfl
        intro p hp
        rw [hf,pow_two,Finset.sum_mul]
        apply sum_congr rfl
        intro a ha
        rw [Finset.mul_sum]
    _ = ∑ A ∈ F, ∑ B ∈ F, ∑ p : α,
      (if p ∈ A then 1 else 0) * (if p ∈ B then 1 else 0) := by
        rw [Finset.sum_comm]
        apply sum_congr rfl
        intro a ha
        rw [Finset.sum_comm]
    _ = _ := by
      apply sum_congr rfl
      intro a ha
      apply sum_congr rfl
      intro b hb
      have he : ∀ p : α, (if p ∈ a then 1 else 0) * (if p ∈ b then 1 else 0) =
          (if p ∈ a ∩ b then 1 else 0) := by
        intro p
        by_cases ha : p ∈ a <;> by_cases hb : p ∈ b <;> simp [ha,hb]
      simp only [he,Finset.sum_boole]
      have hs : (univ.filter (fun p : α => p ∈ a ∩ b)) = a ∩ b := by
        ext p
        simp
      rw [hs]
      rfl

theorem bounded_degree_intersecting (F : Finset (Finset α))
    (h : ∀ A ∈ F, A.card = 7)
    (hi : ∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty)
    (hd : ∀ p : α, degree F p ≤ 31) : F.card ≤ 211 := by
  classical
  have hu : (∑ p : α, degree F p ^ 2) ≤ 31 * (7 * F.card) := by
    rw [← degree_sum F h,Finset.mul_sum]
    apply sum_le_sum
    intro p hp
    rw [pow_two]
    exact Nat.mul_le_mul_right _ (hd p)
  have hl : F.card * (F.card + 6) ≤ ∑ A ∈ F, ∑ B ∈ F, (A ∩ B).card := by
    have hrow : ∀ A ∈ F, F.card + 6 ≤ ∑ B ∈ F, (A ∩ B).card := by
      intro A hA
      rw [← Finset.sum_erase_add _ _ hA,inter_self,h A hA]
      have hh : (F.erase A).card ≤ ∑ B ∈ F.erase A, (A ∩ B).card := by
        calc
          _ = ∑ _B ∈ F.erase A, 1 := by simp
          _ ≤ _ := by
            apply sum_le_sum
            intro B hB
            exact Finset.Nonempty.card_pos (hi A hA B (mem_of_mem_erase hB))
      rw [card_erase_of_mem hA] at hh
      have := card_pos.mpr ⟨A,hA⟩
      omega
    calc
      _ = ∑ _A ∈ F, (F.card + 6) := by simp
      _ ≤ _ := sum_le_sum hrow
  rw [← degree_square_sum] at hl
  by_contra! hbig
  have hp : 0 < F.card := by omega
  have hm : F.card * 217 < F.card * (F.card + 6) :=
    Nat.mul_lt_mul_of_pos_left (by omega) hp
  omega

theorem chromatic_arithmetic (β : ℕ) (hβ : β ≤ 30) :
    21 * 211 * (30 - β) < (127 - β) * (63 - β) * (31 - β) := by
  interval_cases β <;> decide

end FiniteGeometry.KneserIncidence
