import Mathlib

/-!
# Item 11: the local case analysis of the reflex-corner bound

A missing cell `c = [0,1]^2` has four edge neighbours `L, R, B, T` and four
diagonal neighbours `LB, RB, LT, RT` (true = the neighbour belongs to `P`).
A corner of `c` is counted in `r` when the three other cells at that corner
are all in `P`. A corner point of `c` lies in `P` when at least one of those
three cells is in `P`.

The theorem below is the finite part of the proof in the argument for item 11:
if the four edge neighbours are not all present (no hole at `c`), then at
most two corners are counted, and if two are counted then all four corner
points of `c` lie in `P` (so `c ⊆ conv P`). The geometric step (a counted
corner gives a triangle of area 1/2 inside `conv P`) is in the note.
-/

namespace DiscreteGeometry

/-- number of counted (reflex) corners of the missing cell -/
def reflexCount (L R B T LB RB LT RT : Bool) : ℕ :=
  (if L && B && LB then 1 else 0) + (if B && R && RB then 1 else 0) +
  (if R && T && RT then 1 else 0) + (if T && L && LT then 1 else 0)

/-- all four corner points of the missing cell lie in `P` -/
def allCornersIn (L R B T LB RB LT RT : Bool) : Bool :=
  (L || B || LB) && (B || R || RB) && (R || T || RT) && (T || L || LT)

theorem reflex_local (L R B T LB RB LT RT : Bool) (h : ¬ (L && R && B && T) = true) :
    reflexCount L R B T LB RB LT RT ≤ 2 ∧
    (reflexCount L R B T LB RB LT RT = 2 → allCornersIn L R B T LB RB LT RT = true) := by
  revert L R B T LB RB LT RT
  decide

end DiscreteGeometry
