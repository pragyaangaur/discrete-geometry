import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! Identifying codes in the three-dimensional Hamming graph.
The concrete witnesses are from Contribution 42 of Sascha Kurz's private
23 December 2026 supplement. Their mathematical verification is independent
of the search that produced them. -/

namespace FiniteGeometry.IdentifyingCodes

abbrev Vertex (q : ℕ) := Fin q × Fin q × Fin q

/-- Closed Hamming neighborhood of radius one. -/
def adjacentOrEqual {q : ℕ} (v w : Vertex q) : Bool :=
  (v.1 == w.1 && v.2.1 == w.2.1) ||
  (v.1 == w.1 && v.2.2 == w.2.2) ||
  (v.2.1 == w.2.1 && v.2.2 == w.2.2)

/-- Hamming distance is the number of coordinates on which two vertices differ. -/
def hammingDistance {q : ℕ} (v w : Vertex q) : ℕ :=
  (if v.1 = w.1 then 0 else 1) + (if v.2.1 = w.2.1 then 0 else 1) +
    (if v.2.2 = w.2.2 then 0 else 1)

theorem adjacentOrEqual_iff {q : ℕ} (v w : Vertex q) :
    adjacentOrEqual v w = true ↔ hammingDistance v w ≤ 1 := by
  by_cases h₁ : v.1 = w.1 <;> by_cases h₂ : v.2.1 = w.2.1 <;>
    by_cases h₃ : v.2.2 = w.2.2 <;> simp [adjacentOrEqual, hammingDistance, h₁, h₂, h₃]

/-- The set of codewords in a vertex's closed neighborhood. -/
def signature {q : ℕ} (C : Finset (Vertex q)) (v : Vertex q) : Finset (Vertex q) :=
  C.filter fun w => adjacentOrEqual v w

/-- Every vertex has a nonempty identifier and every two distinct vertices
have distinct identifiers. -/
def IsIdentifying {q : ℕ} (C : Finset (Vertex q)) : Prop :=
  (∀ v, (signature C v).Nonempty) ∧ Function.Injective (signature C)

def code5 : Finset (Vertex 5) :=
  {(0,1,4), (0,2,3), (0,3,0), (0,4,3), (0,4,4), (1,0,1), (1,0,4), (1,1,2),
   (1,2,1), (1,3,4), (2,1,0), (2,2,3), (2,3,1), (2,4,2), (3,0,0), (3,1,3),
   (3,2,1), (3,3,2), (4,0,1), (4,0,2), (4,2,4), (4,4,0), (4,4,3)}

def code6 : Finset (Vertex 6) :=
  {(0,1,1), (0,1,2), (0,2,5), (0,4,0), (0,5,4), (1,0,1), (1,1,5), (1,3,4),
   (1,4,2), (1,4,3), (1,5,3), (2,0,2), (2,0,5), (2,1,4), (2,2,1), (2,3,0),
   (2,4,5), (3,0,4), (3,1,1), (3,2,0), (3,2,3), (3,5,0), (4,0,0), (4,1,3),
   (4,3,2), (4,3,4), (4,4,1), (4,5,5), (5,0,3), (5,1,0), (5,2,2), (5,3,3),
   (5,3,5), (5,4,4), (5,5,1)}

/-- Counting distinct signatures and checking domination is equivalent to
an identifying code. This avoids a quadratic verification of vertex pairs. -/
theorem identifying_of_card_image {q : ℕ} (C : Finset (Vertex q))
    (hdom : ∀ v, (signature C v).Nonempty)
    (hinj : (Finset.univ.image (signature C)).card = (Finset.univ : Finset (Vertex q)).card) :
    IsIdentifying C := by
  refine ⟨hdom, ?_⟩
  intro v w h
  exact (Finset.card_image_iff.mp hinj) (Finset.mem_univ v) (Finset.mem_univ w) h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code5_identifying : IsIdentifying code5 := by
  apply identifying_of_card_image
  · decide
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code6_identifying : IsIdentifying code6 := by
  apply identifying_of_card_image
  · decide
  · decide

theorem exists_identifying_five : ∃ C : Finset (Vertex 5), IsIdentifying C ∧ C.card = 23 :=
  ⟨code5, code5_identifying, by decide⟩

theorem exists_identifying_six : ∃ C : Finset (Vertex 6), IsIdentifying C ∧ C.card = 35 :=
  ⟨code6, code6_identifying, by decide⟩

end FiniteGeometry.IdentifyingCodes
