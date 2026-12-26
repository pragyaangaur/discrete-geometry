import FiniteGeometry.IdentifyingCodes

/-! Contribution 42: independently found size-34 identifying code on six symbols. -/
namespace FiniteGeometry.IdentifyingCodes

def code6_size34 : Finset (Vertex 6) :=
  {(0,0,4), (0,1,0), (0,2,1), (0,3,1), (0,3,5), (0,4,3), (1,0,5), (1,1,4),
   (1,3,0), (1,3,2), (1,4,1), (1,5,3), (2,0,2), (2,2,3), (2,3,5), (2,4,0),
   (2,5,4), (3,0,3), (3,1,2), (3,2,4), (3,4,5), (3,5,0), (4,0,1), (4,0,3),
   (4,1,1), (4,2,5), (4,4,5), (4,5,1), (4,5,2), (5,1,3), (5,2,5), (5,3,0),
   (5,3,4), (5,4,2)}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem code6_size34_identifying : IsIdentifying code6_size34 := by
  apply identifying_of_card_image
  · decide
  · decide

theorem exists_identifying_six34 : ∃ C : Finset (Vertex 6), IsIdentifying C ∧ C.card = 34 :=
  ⟨code6_size34, code6_size34_identifying, by decide⟩

end FiniteGeometry.IdentifyingCodes
