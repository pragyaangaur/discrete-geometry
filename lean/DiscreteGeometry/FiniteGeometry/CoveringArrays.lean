import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic

/-! Contribution 41: a strength-five covering array with exactly four
nonuniform columns. The 52-row witness is supplied in the supplement. -/

namespace FiniteGeometry.CoveringArrays

abbrev Row (n : ℕ) := Finset (Fin n)
abbrev ArrayCode (n : ℕ) := Finset (Row n)

/-- A row is the subset of columns occupied by ones. Projection is intersection. -/
def project {n : ℕ} (A : ArrayCode n) (T : Finset (Fin n)) : Finset (Row n) :=
  A.image fun row => row ∩ T

/-- Every assignment of zeros and ones is realized on every `t` columns. -/
def HasStrength {n : ℕ} (A : ArrayCode n) (t : ℕ) : Prop :=
  ∀ T : Finset (Fin n), T.card = t → project A T = T.powerset

/-- Number of ones in a column. -/
def weight {n : ℕ} (A : ArrayCode n) (i : Fin n) : ℕ :=
  (A.filter fun row => i ∈ row).card

/-- The number of columns whose numbers of zeros and ones differ. -/
def nonuniform {n : ℕ} (A : ArrayCode n) : ℕ :=
  (Finset.univ.filter fun i => 2 * weight A i ≠ A.card).card

/-- A projection has all patterns if its image cardinality is correct. -/
theorem project_eq_of_card {n : ℕ} (A : ArrayCode n) (T : Finset (Fin n))
    (h : (project A T).card = 2 ^ T.card) : project A T = T.powerset := by
  classical
  have hsub : project A T ⊆ T.powerset := by
    intro u hu
    obtain ⟨row,_,rfl⟩ := Finset.mem_image.mp hu
    exact Finset.mem_powerset.mpr Finset.inter_subset_right
  apply Finset.eq_of_subset_of_card_le hsub
  rw [h, Finset.card_powerset]

/-- The finite check ranges over precisely the subsets of size `t`. -/
theorem strength_of_check {n t : ℕ} (A : ArrayCode n)
    (h : ((Finset.univ : Finset (Fin n)).powersetCard t |>.filter
      (fun T => (project A T).card ≠ 2^t)) = ∅) : HasStrength A t := by
  intro T hT
  apply project_eq_of_card
  rw [hT]
  by_contra hn
  have hbad : T ∈ ((Finset.univ : Finset (Fin n)).powersetCard t).filter
      (fun T => (project A T).card ≠ 2^t) :=
    Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hT⟩,hn⟩
  rw [h] at hbad
  exact Finset.notMem_empty _ hbad

/-- Decode a binary integer with least significant bit first. -/
def rowOfNat (n k : ℕ) : Row n := Finset.univ.filter fun i => k.testBit i.val

def witness : ArrayCode 8 :=
  ({0,11,12,18,21,31,39,42,45,49,54,56,67,70,77,84,89,90,96,101,105,110,115,124,
    127,129,135,142,147,148,152,157,162,164,169,181,187,190,194,197,200,203,209,215,
    222,227,236,239,240,246,250,253} : Finset ℕ).image (rowOfNat 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem witness_strength : HasStrength witness 5 := by
  apply strength_of_check
  decide

theorem witness_card : witness.card = 52 := by decide

theorem witness_nonuniform : nonuniform witness = 4 := by decide

theorem exists_array : ∃ A : ArrayCode 8, A.card = 52 ∧ HasStrength A 5 ∧ nonuniform A = 4 :=
  ⟨witness, witness_card, witness_strength, witness_nonuniform⟩

end FiniteGeometry.CoveringArrays
