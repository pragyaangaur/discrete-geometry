import FiniteGeometry.IdentifyingSeven

/-! A smaller independently found witness for alphabet size seven. -/
namespace FiniteGeometry.IdentifyingCodes

def code7_size47 : Finset (Vertex 7) :=
  {(0,0,6), (0,1,3), (0,2,1), (0,3,5), (0,4,4), (0,5,0), (1,0,5), (1,1,2),
   (1,2,4), (1,3,1), (1,4,3), (1,5,1), (1,6,0), (2,0,3), (2,1,1), (2,2,5),
   (2,3,2), (2,4,2), (2,5,3), (2,6,4), (3,1,4), (3,2,6), (3,3,0), (3,4,6),
   (3,5,5), (3,6,3), (4,0,1), (4,1,0), (4,2,1), (4,3,2), (4,4,6), (4,6,5),
   (5,0,4), (5,1,6), (5,2,0), (5,3,3), (5,4,5), (5,5,2), (5,6,1), (6,0,0),
   (6,0,2), (6,3,1), (6,5,3), (6,5,4), (6,5,5), (6,6,2), (6,6,6)}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem code7_size47_identifying : IsIdentifying code7_size47 := by
  apply identifying_of_card_image
  · decide
  · decide

theorem exists_identifying_seven47 : ∃ C : Finset (Vertex 7), IsIdentifying C ∧ C.card = 47 :=
  ⟨code7_size47, code7_size47_identifying, by decide⟩

end FiniteGeometry.IdentifyingCodes
