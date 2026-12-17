import Mathlib

/-! Reorienting maximal minors and the signed determinant estimate. -/
namespace DiscreteGeometry.TangentOrder
open Finset
variable {α : Type*} [DecidableEq α]

lemma exchange_const {G : Type*} (F : Finset α → G) (n : ℕ)
    (U : Set α)
    (h : ∀ (a : Finset α) (x y : α), a.card + 1 = n →
      (↑a : Set α) ⊆ U → x ∈ U → y ∈ U → x ∉ a → y ∉ a →
      F (insert x a) = F (insert y a))
    (s t : Finset α) (hs : s.card = n) (ht : t.card = n)
    (su : (↑s : Set α) ⊆ U) (tu : (↑t : Set α) ⊆ U) : F s = F t := by
  by_cases sub : s ⊆ t
  · rw [eq_of_subset_of_card_le sub (by omega)]
  obtain ⟨x,xs,xt⟩ := Finset.not_subset.mp sub
  have ts : ¬ t ⊆ s := by
    intro h'
    exact sub (eq_of_subset_of_card_le h' (by omega)).symm.subset
  obtain ⟨y,yt,ys⟩ := Finset.not_subset.mp ts
  have hu : (↑(s.erase x) : Set α) ⊆ U := by
    intro z hz
    exact su (mem_of_mem_erase hz)
  have hy : y ∉ s.erase x := fun h' => ys (mem_of_mem_erase h')
  have hc : (s.erase x).card + 1 = n := by rw [card_erase_add_one xs, hs]
  have step := h (s.erase x) x y hc hu (su xs) (tu yt) (notMem_erase x s) hy
  rw [insert_erase xs] at step
  refine step.trans (exchange_const F n U h (insert y (s.erase x)) t ?_ ht ?_ tu)
  · rw [card_insert_of_notMem hy, hc]
  · intro z hz
    rcases mem_insert.mp hz with rfl | hh
    · exact tu yt
    · exact hu hh
termination_by (s \ t).card
decreasing_by
  apply card_lt_card
  constructor
  · intro z hz
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hz
    rcases mem_insert.mp ha with rfl | hh
    · exact (hb yt).elim
    · exact mem_sdiff.mpr ⟨mem_of_mem_erase hh,hb⟩
  · intro h'
    have hx := mem_sdiff.mp (h' (mem_sdiff.mpr ⟨xs,xt⟩))
    rcases mem_insert.mp hx.1 with he | hh
    · exact ys (he ▸ xs)
    · exact notMem_erase x s hh

abbrev Bit := ZMod 2

lemma double_zero (x : Bit) : x+x=0 := by
  have he : (2 : Bit) = 0 := by decide
  rw [← two_mul, he, zero_mul]

lemma ratio_independent (F : Finset α → Bit) (n : ℕ) (i j : α)
    (rect : ∀ (a : Finset α) (x y : α), a.card + 1 = n →
      i ∉ a → j ∉ a → x ≠ i → x ≠ j → y ≠ i → y ≠ j → x ∉ a → y ∉ a →
      F (insert i (insert x a)) + F (insert j (insert x a)) =
      F (insert i (insert y a)) + F (insert j (insert y a)))
    (s t : Finset α) (hs : s.card = n) (ht : t.card = n)
    (si : i ∉ s) (sj : j ∉ s) (ti : i ∉ t) (tj : j ∉ t) :
    F (insert i s)+F (insert j s) = F (insert i t)+F (insert j t) := by
  apply exchange_const (fun a => F (insert i a)+F (insert j a)) n
    {x | x ≠ i ∧ x ≠ j} _ s t hs ht
  · intro z hz
    exact ⟨fun h => si (h ▸ (show z ∈ s from hz)), fun h => sj (h ▸ (show z ∈ s from hz))⟩
  · intro z hz
    exact ⟨fun h => ti (h ▸ (show z ∈ t from hz)), fun h => tj (h ▸ (show z ∈ t from hz))⟩
  · intro a x y ha hu hx hy
    exact rect a x y ha (fun hm => (hu hm).1 rfl) (fun hm => (hu hm).2 rfl)
      hx.1 hx.2 hy.1 hy.2

lemma reorient (F : Finset α → Bit) (tag : α → Bit) (d : ℕ)
    (h : ∀ (a : Finset α) (i j : α), a.card + 1 = d → i ∉ a → j ∉ a →
      F (insert i a)+F (insert j a) = tag i + tag j)
    (s t : Finset α) (hs : s.card = d) (ht : t.card = d) :
    F s + ∑ i ∈ s, tag i = F t + ∑ i ∈ t, tag i := by
  refine exchange_const (fun a => F a + ∑ i ∈ a, tag i) d Set.univ ?_ s t hs ht
    (Set.subset_univ _) (Set.subset_univ _)
  intro a x y ha _ _ _ hx hy
  rw [sum_insert hx, sum_insert hy]
  have he := h a x y ha hx hy
  have hm : F (insert x a) + tag x = F (insert y a) + tag y := by
    calc
      _ = F (insert x a) + F (insert y a) + tag x + F (insert y a) := by
        rw [add_right_comm (F (insert x a)), add_assoc, double_zero, add_zero]
      _ = _ := by rw [he, add_right_comm (tag x), double_zero, zero_add, add_comm]
  rw [← add_assoc, ← add_assoc, hm]

lemma defect (u : ℝ) : |u| = u+2*max (-u) 0 := by
  rcases le_total u 0 with hu | hu
  · rw [abs_of_nonpos hu,max_eq_left (by linarith)];ring
  · rw [abs_of_nonneg hu,max_eq_right (by linarith)];ring

end DiscreteGeometry.TangentOrder
