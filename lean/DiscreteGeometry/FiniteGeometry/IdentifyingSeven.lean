import FiniteGeometry.IdentifyingCodes

/-! Contribution 42: independently found 48-word identifying code on seven symbols. -/

namespace FiniteGeometry.IdentifyingCodes

def code7 : Finset (Vertex 7) :=
  {(0,0,4), (0,1,1), (0,3,0), (0,4,3), (0,5,5), (0,6,6), (1,0,3), (1,1,5),
   (1,2,0), (1,2,1), (1,3,2), (1,4,4), (1,5,6), (1,6,1), (2,0,1), (2,0,5),
   (2,1,1), (2,3,3), (2,5,2), (2,6,4), (3,0,0), (3,1,4), (3,2,2), (3,2,5),
   (3,3,3), (3,3,6), (3,5,0), (4,1,2), (4,2,3), (4,2,6), (4,3,1), (4,3,4),
   (4,4,6), (4,6,5), (5,0,2), (5,1,1), (5,2,4), (5,2,5), (5,4,1), (5,5,3),
   (5,6,0), (6,0,6), (6,1,0), (6,3,1), (6,4,0), (6,4,2), (6,5,0), (6,6,2)}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem code7_identifying : IsIdentifying code7 := by
  apply identifying_of_card_image
  · decide
  · decide

theorem exists_identifying_seven : ∃ C : Finset (Vertex 7), IsIdentifying C ∧ C.card = 48 :=
  ⟨code7, code7_identifying, by decide⟩

theorem counterexample_seven : ∃ C : Finset (Vertex 7), IsIdentifying C ∧ C.card < 7*7 :=
  ⟨code7, code7_identifying, by decide⟩

end FiniteGeometry.IdentifyingCodes
