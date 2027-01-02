import FiniteGeometry.AsymmetricCover

namespace FiniteGeometry.AsymmetricCoverEight

open scoped BigOperators
open FiniteGeometry.AsymmetricCover

/-- Weight-layer profile predicate on `Fin 8` for layers `0..7` (layer 8 is always 1). -/
def IsProfile8 (C : Finset (Finset (Fin 8))) (a0 a1 a2 a3 a4 a5 a6 a7 : ℕ) : Prop :=
  layer C 0 = a0 ∧ layer C 1 = a1 ∧ layer C 2 = a2 ∧ layer C 3 = a3 ∧
  layer C 4 = a4 ∧ layer C 5 = a5 ∧ layer C 6 = a6 ∧ layer C 7 = a7

/-- Cardinality upper bound for each weight layer on `Fin 8`. -/
theorem layer8_le_choose (C : Finset (Finset (Fin 8))) (i : ℕ) :
    layer C i ≤ (8 : ℕ).choose i := by
  unfold layer
  have hsub : C.filter (fun c => c.card = i) ⊆ (Finset.univ : Finset (Fin 8)).powersetCard i := by
    intro c hc
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ c, (Finset.mem_filter.mp hc).2⟩
  calc
    (C.filter (fun c => c.card = i)).card
        ≤ ((Finset.univ : Finset (Fin 8)).powersetCard i).card := Finset.card_le_card hsub
    _ = (8 : ℕ).choose i := by simp [Finset.card_powersetCard]

/-- Boolean check matching `solve8.passesProfile` and `solve8.passesExtra` at `(n, M) = (8, 22)`. -/
def validProfile8 (a0 a1 a2 a3 a4 a5 a6 a7 : ℕ) : Bool :=
  (a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 == 21) &&
  (a0 ≤ 1) && (a1 ≤ 8) && (a2 ≤ 28) && (a3 ≤ 56) &&
  (a4 ≤ 70) && (a5 ≤ 56) && (a6 ≤ 28) && (a7 ≤ 8) &&
  (1 ≤ a0 + a1 + a2) &&
  (8 ≤ a1 + 2 * a2 + 3 * a3) &&
  (28 ≤ a2 + 3 * a3 + 6 * a4) &&
  (56 ≤ a3 + 4 * a4 + 10 * a5) &&
  (70 ≤ a4 + 5 * a5 + 15 * a6) &&
  (56 ≤ a5 + 6 * a6 + 21 * a7) &&
  (28 ≤ a6 + 7 * a7 + 28) &&
  (8 ≤ a7 + 8) &&
  (8 * 14 ≤ a1 + 2 * a2 + 3 * a3 + 4 * a4 + 5 * a5 + 6 * a6 + 7 * a7 + 8) &&
  (28 * 8 ≤ a2 + 3 * a3 + 6 * a4 + 10 * a5 + 15 * a6 + 21 * a7 + 28) &&
  (56 * 5 ≤ a3 + 4 * a4 + 10 * a5 + 20 * a6 + 35 * a7 + 56) &&
  (70 * 3 ≤ a4 + 5 * a5 + 15 * a6 + 35 * a7 + 70) &&
  (56 * 2 ≤ a5 + 6 * a6 + 21 * a7 + 56) &&
  (a7 ≤ 6 || false) &&
  (Nat.choose (8 - a7) 3 ≤ (6 - a7) * a6 + a5) &&
  (a7 > 4 || Nat.choose (8 - a7) 4 ≤ Nat.choose (6 - a7) 2 * a6 + (5 - a7) * a5 + a4) &&
  (!(a4 ≥ 3 && a2 + 3 * a3 + 6 * a4 == 28))

/-- Exact list of the 53 surviving profiles at `(n, M) = (8, 22)` enumerated by `solve8.py`. -/
def survivingProfiles8 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (0, 0, 1, 2, 4, 4, 10, 0, 1),
  (0, 0, 1, 2, 4, 5, 8, 1, 1),
  (0, 0, 1, 2, 4, 4, 9, 1, 1),
  (0, 0, 1, 2, 4, 6, 6, 2, 1),
  (0, 0, 1, 2, 5, 4, 7, 2, 1),
  (0, 0, 1, 2, 4, 5, 7, 2, 1),
  (0, 0, 1, 2, 4, 4, 8, 2, 1),
  (0, 0, 1, 2, 4, 7, 4, 3, 1),
  (0, 0, 1, 2, 5, 5, 5, 3, 1),
  (0, 0, 1, 2, 4, 6, 5, 3, 1),
  (0, 0, 1, 2, 6, 3, 6, 3, 1),
  (0, 0, 1, 3, 4, 4, 6, 3, 1),
  (0, 0, 1, 2, 5, 4, 6, 3, 1),
  (0, 0, 1, 2, 4, 5, 6, 3, 1),
  (0, 0, 1, 2, 4, 4, 7, 3, 1),
  (0, 0, 1, 2, 4, 8, 2, 4, 1),
  (0, 0, 1, 2, 5, 6, 3, 4, 1),
  (0, 0, 1, 2, 4, 7, 3, 4, 1),
  (0, 0, 1, 2, 6, 4, 4, 4, 1),
  (0, 0, 1, 3, 4, 5, 4, 4, 1),
  (0, 0, 1, 2, 5, 5, 4, 4, 1),
  (0, 0, 1, 2, 4, 6, 4, 4, 1),
  (0, 0, 1, 2, 6, 3, 5, 4, 1),
  (0, 0, 1, 4, 3, 4, 5, 4, 1),
  (0, 0, 2, 2, 4, 4, 5, 4, 1),
  (0, 1, 0, 3, 4, 4, 5, 4, 1),
  (0, 0, 1, 3, 4, 4, 5, 4, 1),
  (0, 0, 1, 2, 5, 4, 5, 4, 1),
  (0, 0, 1, 2, 4, 5, 5, 4, 1),
  (0, 0, 1, 2, 4, 4, 6, 4, 1),
  (0, 0, 1, 3, 5, 4, 3, 5, 1),
  (0, 0, 1, 2, 6, 4, 3, 5, 1),
  (0, 0, 1, 4, 3, 5, 3, 5, 1),
  (0, 0, 2, 2, 4, 5, 3, 5, 1),
  (0, 1, 0, 3, 4, 5, 3, 5, 1),
  (0, 0, 1, 3, 4, 5, 3, 5, 1),
  (0, 0, 1, 2, 5, 5, 3, 5, 1),
  (0, 0, 1, 2, 4, 6, 3, 5, 1),
  (0, 0, 1, 2, 6, 3, 4, 5, 1),
  (0, 1, 0, 4, 3, 4, 4, 5, 1),
  (0, 0, 1, 4, 3, 4, 4, 5, 1),
  (0, 0, 3, 1, 4, 4, 4, 5, 1),
  (0, 1, 1, 2, 4, 4, 4, 5, 1),
  (0, 0, 2, 2, 4, 4, 4, 5, 1),
  (1, 0, 0, 3, 4, 4, 4, 5, 1),
  (0, 1, 0, 3, 4, 4, 4, 5, 1),
  (0, 0, 1, 3, 4, 4, 4, 5, 1),
  (0, 0, 1, 2, 5, 4, 4, 5, 1),
  (0, 0, 1, 2, 4, 5, 4, 5, 1),
  (0, 0, 1, 2, 4, 4, 5, 5, 1),
  (0, 0, 1, 2, 5, 4, 3, 6, 1),
  (0, 0, 1, 2, 4, 5, 3, 6, 1),
  (0, 0, 1, 2, 4, 4, 4, 6, 1)
]

theorem survivingProfiles8_length : survivingProfiles8.length = 53 := by decide

theorem survivingProfiles8_all_valid :
    survivingProfiles8.all (fun p =>
      validProfile8 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1) = true := by
  decide

end FiniteGeometry.AsymmetricCoverEight
