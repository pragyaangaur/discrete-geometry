import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic

/-! Contribution 33: 35 permutations on seven symbols at minimum Chebyshev distance four. -/

namespace FiniteGeometry.PermutationCodes

abbrev Word := Fin 7 → Fin 7
abbrev Code := Finset Word

/-- Chebyshev distance at least four, in zero-based symbols. -/
def Separated (p q : Word) : Prop :=
  ∃ i : Fin 7, (p i).val + 4 ≤ (q i).val ∨ (q i).val + 4 ≤ (p i).val

instance (p q : Word) : Decidable (Separated p q) :=
  inferInstanceAs (Decidable (∃ i : Fin 7, (p i).val + 4 ≤ (q i).val ∨ (q i).val + 4 ≤ (p i).val))

def IsCode (C : Code) : Prop :=
  (∀ p ∈ C, Function.Injective p) ∧ ∀ p ∈ C, ∀ q ∈ C, p ≠ q → Separated p q

/-- Which four positions contain symbols in the lower interval {0,1,2,3}. -/
def lowPositions (p : Word) : Finset (Fin 7) :=
  Finset.univ.filter fun i => (p i).val < 4

/-- A permutation has precisely four lower-interval positions. -/
theorem lowPositions_card (p : Word) (hp : Function.Injective p) : (lowPositions p).card = 4 := by
  classical
  have hs : Function.Surjective p := Finite.injective_iff_surjective.mp hp
  have heq : (lowPositions p).image p = Finset.univ.filter (fun x : Fin 7 => x.val < 4) := by
    ext x
    simp only [Finset.mem_image, lowPositions, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact hi
    · intro hx
      obtain ⟨i,rfl⟩ := hs x
      exact ⟨i,hx,rfl⟩
  rw [← Finset.card_image_of_injective _ hp, heq]
  decide

/-- Two separated words cannot have the same set of lower-interval positions. -/
theorem lowPositions_ne {p q : Word} (hs : Separated p q) : lowPositions p ≠ lowPositions q := by
  intro heq
  obtain ⟨i,hi⟩ := hs
  have hiff : (p i).val < 4 ↔ (q i).val < 4 := by
    have := Finset.ext_iff.mp heq i
    simpa [lowPositions] using this
  have hp : (p i).val < 7 := (p i).isLt
  have hq : (q i).val < 7 := (q i).isLt
  by_cases h : (p i).val < 4
  · have h' := hiff.mp h
    omega
  · have h' : ¬ (q i).val < 4 := fun h' => h (hiff.mpr h')
    omega

/-- There are only 35 four-subsets of seven positions. -/
theorem upper_bound (C : Code) (hC : IsCode C) : C.card ≤ 35 := by
  classical
  have hinj : Set.InjOn lowPositions (C : Set Word) := by
    intro p hp q hq heq
    by_contra hne
    exact lowPositions_ne (hC.2 p hp q hq hne) heq
  have hcard : (C.image lowPositions).card = C.card := Finset.card_image_iff.mpr hinj
  have hsub : C.image lowPositions ⊆ (Finset.univ : Finset (Fin 7)).powersetCard 4 := by
    intro A hA
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hA
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, lowPositions_card p (hC.1 p hp)⟩
  have hle := Finset.card_le_card hsub
  rw [hcard, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at hle
  exact hle.trans (by decide)

/-- Five representatives, zero-based, supplied in Contribution 33. -/
def reps : Finset Word :=
  {![0,1,2,3,5,6,4], ![0,6,5,2,4,3,1], ![0,6,1,3,5,4,2],
   ![0,4,3,6,1,5,2], ![0,3,2,5,1,4,6]}

/-- All seven rotations of one word; `Fin` addition is cyclic. -/
def rotations (p : Word) : Code := Finset.univ.image fun j : Fin 7 => fun i => p (i+j)

def code : Code := reps.biUnion rotations

/-- The exhibited family is invariant under cyclic shifts of positions. -/
theorem code_shift_closed (p : Word) (hp : p ∈ code) (j : Fin 7) :
    (fun i => p (i+j)) ∈ code := by
  obtain ⟨b,hb,hpb⟩ := Finset.mem_biUnion.mp hp
  obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hpb
  apply Finset.mem_biUnion.mpr
  refine ⟨b,hb,Finset.mem_image.mpr ⟨j+l,Finset.mem_univ _,?_⟩⟩
  funext i
  rw [← add_assoc]

/-- Finite verification via the two finite sets of possible defects. -/
theorem is_code_of_checks (C : Code)
    (hperm : (C.filter fun p => (Finset.univ.image p).card ≠ 7) = ∅)
    (hsep : (C.offDiag.filter fun pq => ¬ Separated pq.1 pq.2) = ∅) : IsCode C := by
  classical
  constructor
  · intro p hp
    have hcard : (Finset.univ.image p).card = (Finset.univ : Finset (Fin 7)).card := by
      by_contra hne
      have hbad : p ∈ C.filter fun p => (Finset.univ.image p).card ≠ 7 := by
        apply Finset.mem_filter.mpr
        exact ⟨hp, by simpa using hne⟩
      rw [hperm] at hbad
      exact Finset.notMem_empty _ hbad
    intro i j hij
    exact (Finset.card_image_iff.mp hcard) (Finset.mem_univ i) (Finset.mem_univ j) hij
  · intro p hp q hq hpq
    by_contra h
    have hbad : (p,q) ∈ C.offDiag.filter fun pq => ¬ Separated pq.1 pq.2 := by
      exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hp,hq,hpq⟩, h⟩
    rw [hsep] at hbad
    exact Finset.notMem_empty _ hbad

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem code_valid : IsCode code := by
  apply is_code_of_checks
  · decide
  · decide

theorem code_card : code.card = 35 := by decide

theorem exists_optimal_code : ∃ C : Code, IsCode C ∧ C.card = 35 ∧
    ∀ D : Code, IsCode D → D.card ≤ C.card :=
  ⟨code, code_valid, code_card, fun D hD => by rw [code_card]; exact upper_bound D hD⟩

theorem exists_optimal_cyclic_code : ∃ C : Code, IsCode C ∧ C.card = 35 ∧
    (∀ p ∈ C, ∀ j : Fin 7, (fun i => p (i+j)) ∈ C) ∧
    ∀ D : Code, IsCode D → D.card ≤ C.card :=
  ⟨code, code_valid, code_card, code_shift_closed,
    fun D hD => by rw [code_card]; exact upper_bound D hD⟩

end FiniteGeometry.PermutationCodes
