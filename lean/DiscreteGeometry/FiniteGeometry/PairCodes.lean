import FiniteGeometry.WindowPlotkin
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Prod

open Finset
namespace FiniteGeometry.PairCodes

open WindowPlotkin

abbrev Triple (q : ℕ) := ZMod q × ZMod q × ZMod q

def dot {q : ℕ} (a b : Triple q) : ZMod q :=
  a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2

def code {q n : ℕ} (g : Fin n → Triple q) (a : Triple q) (i : Fin n) :=
  dot a (g i)

theorem dot_sub {q : ℕ} (a b c : Triple q) :
    dot (a-b) c = dot a c - dot b c := by
  simp only [dot, Prod.fst_sub, Prod.snd_sub]
  ring

theorem dist_sub {q n : ℕ} [NeZero q] [NeZero n]
    (g : Fin n → Triple q) (x y : Triple q) :
    distance (cyclicWindows (b := 2) (code g)) x y =
    distance (cyclicWindows (b := 2) (code g)) (x-y) 0 := by
  classical
  unfold distance
  apply sum_congr rfl
  intro i hi
  have h : cyclicWindows (b := 2) (code g) x i =
      cyclicWindows (b := 2) (code g) y i ↔
      cyclicWindows (b := 2) (code g) (x-y) i =
      cyclicWindows (b := 2) (code g) 0 i := by
    simp only [funext_iff, cyclicWindows, code, dot_sub]
    have hz : ∀ z : Triple q, dot 0 z = 0 := by
      intro z
      simp [dot]
    simp only [hz, sub_eq_zero]
  simp only [h]

theorem distance_of_weight {q n : ℕ} [NeZero q] [NeZero n]
    (g : Fin n → Triple q) (d : ℕ)
    (h : ∀ a : Triple q, a ≠ 0 →
      d ≤ distance (cyclicWindows (b := 2) (code g)) a 0) :
    ∀ x y : Triple q, x ≠ y →
      d ≤ distance (cyclicWindows (b := 2) (code g)) x y := by
  intro x y hxy
  rw [dist_sub]
  exact h _ (sub_ne_zero.mpr hxy)

def g2_3 : Fin 3 → Triple 2 := ![(0,1,0),(1,1,0),(1,1,1)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem witness2_3 : ∀ x y : Triple 2, x ≠ y →
    2 ≤ distance (cyclicWindows (b := 2) (code g2_3)) x y := by
  apply distance_of_weight
  decide

def g2_4 : Fin 4 → Triple 2 := ![(1,0,0),(1,1,1),(0,0,1),(0,1,0)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem witness2_4 : ∀ x y : Triple 2, x ≠ y →
    3 ≤ distance (cyclicWindows (b := 2) (code g2_4)) x y := by
  apply distance_of_weight
  decide

def g2_5 : Fin 5 → Triple 2 := ![(1,0,0),(1,1,0),(0,0,1),(0,1,1),(1,0,1)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem witness2_5 : ∀ x y : Triple 2, x ≠ y →
    4 ≤ distance (cyclicWindows (b := 2) (code g2_5)) x y := by
  apply distance_of_weight
  decide

def g2_6 : Fin 6 → Triple 2 := ![(1,0,0),(0,0,1),(0,1,1),(1,1,1),(1,0,1),(1,1,0)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem witness2_6 : ∀ x y : Triple 2, x ≠ y →
    5 ≤ distance (cyclicWindows (b := 2) (code g2_6)) x y := by
  apply distance_of_weight
  decide

def g2_7 : Fin 7 → Triple 2 := ![(1,1,0),(0,1,0),(0,1,1),(1,0,0),(0,0,1),(1,1,1),(1,0,1)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem witness2_7 : ∀ x y : Triple 2, x ≠ y →
    6 ≤ distance (cyclicWindows (b := 2) (code g2_7)) x y := by
  apply distance_of_weight
  decide

def g3_3 : Fin 3 → Triple 3 := ![(2,2,2),(2,1,0),(2,1,1)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem witness3_3 : ∀ x y : Triple 3, x ≠ y →
    2 ≤ distance (cyclicWindows (b := 2) (code g3_3)) x y := by
  apply distance_of_weight
  decide

def g3_4 : Fin 4 → Triple 3 := ![(2,2,0),(2,1,0),(1,1,2),(1,2,2)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem witness3_4 : ∀ x y : Triple 3, x ≠ y →
    3 ≤ distance (cyclicWindows (b := 2) (code g3_4)) x y := by
  apply distance_of_weight
  decide

def g3_5 : Fin 5 → Triple 3 := ![(1,1,1),(1,0,0),(2,0,2),(2,2,0),(2,1,0)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem witness3_5 : ∀ x y : Triple 3, x ≠ y →
    4 ≤ distance (cyclicWindows (b := 2) (code g3_5)) x y := by
  apply distance_of_weight
  decide

def g3_6 : Fin 6 → Triple 3 := ![(1,0,2),(2,2,0),(0,1,2),(2,0,1),(0,0,2),(0,2,0)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem witness3_6 : ∀ x y : Triple 3, x ≠ y →
    5 ≤ distance (cyclicWindows (b := 2) (code g3_6)) x y := by
  apply distance_of_weight
  decide

def g3_7 : Fin 7 → Triple 3 := ![(0,0,2),(2,2,1),(0,2,0),(1,1,1),(2,1,0),(2,1,1),(1,0,1)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem witness3_7 : ∀ x y : Triple 3, x ≠ y →
    6 ≤ distance (cyclicWindows (b := 2) (code g3_7)) x y := by
  apply distance_of_weight
  decide

def g3_8 : Fin 8 → Triple 3 := ![(0,2,1),(0,0,1),(1,2,0),(2,0,0),(2,1,2),(1,0,1),(0,0,2),(1,1,0)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem witness3_8 : ∀ x y : Triple 3, x ≠ y →
    7 ≤ distance (cyclicWindows (b := 2) (code g3_8)) x y := by
  apply distance_of_weight
  decide

def g3_9 : Fin 9 → Triple 3 := ![(1,0,1),(2,2,2),(2,2,0),(2,0,0),(1,2,2),(1,2,1),(1,1,2),(0,1,1),(2,2,0)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem witness3_9 : ∀ x y : Triple 3, x ≠ y →
    8 ≤ distance (cyclicWindows (b := 2) (code g3_9)) x y := by
  apply distance_of_weight
  decide

def g3_10 : Fin 10 → Triple 3 := ![(2,1,0),(2,1,1),(2,0,2),(2,2,1),(2,2,0),(0,1,1),(1,0,0),(0,0,2),(0,1,0),(1,1,1)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem witness3_10 : ∀ x y : Triple 3, x ≠ y →
    9 ≤ distance (cyclicWindows (b := 2) (code g3_10)) x y := by
  apply distance_of_weight
  decide

def g3_11 : Fin 11 → Triple 3 := ![(1,1,2),(2,2,0),(1,2,1),(1,1,1),(1,2,2),(2,1,0),(0,2,2),(0,2,1),(1,2,0),(1,1,0),(2,1,1)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem witness3_11 : ∀ x y : Triple 3, x ≠ y →
    10 ≤ distance (cyclicWindows (b := 2) (code g3_11)) x y := by
  apply distance_of_weight
  decide

def g3_12 : Fin 12 → Triple 3 := ![(0,2,1),(0,1,1),(2,2,2),(1,0,2),(0,2,0),(1,2,1),(2,0,0),(2,0,2),(2,2,1),(2,2,0),(2,1,2),(2,1,1)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem witness3_12 : ∀ x y : Triple 3, x ≠ y →
    11 ≤ distance (cyclicWindows (b := 2) (code g3_12)) x y := by
  apply distance_of_weight
  decide

def g3_13 : Fin 13 → Triple 3 := ![(2,2,1),(0,0,1),(1,0,2),(2,2,2),(2,1,2),(0,1,1),(1,2,2),(2,2,0),(2,0,0),(2,1,2),(1,2,2),(0,1,0),(0,1,1)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem witness3_13 : ∀ x y : Triple 3, x ≠ y →
    12 ≤ distance (cyclicWindows (b := 2) (code g3_13)) x y := by
  apply distance_of_weight
  decide


theorem length_ge_succ {C A : Type*} [Fintype C] [Fintype A]
    [DecidableEq C] [DecidableEq A] {n q d : ℕ} [NeZero n]
    (c : C → Fin n → A) (hq : 2 ≤ q)
    (ha : Fintype.card A = q) (hc : Fintype.card C = q ^ 3)
    (hd : 0 < d) (h : ∀ x y, x ≠ y →
      d ≤ distance (cyclicWindows (b := 2) c) x y) :
    d + 1 ≤ n := by
  have hb := pair_length_lower c d hq ha hc h
  by_contra! hn
  have hle := Nat.mul_le_mul_right (q ^ 2 + q) (show n ≤ d by omega)
  have he : d * (q ^ 2 + q + 1) = d * (q ^ 2 + q) + d := by ring
  rw [he] at hb
  omega

/-- Every length in the small optimal interval is attained over the binary alphabet. -/
theorem binary_small_interval (n : ℕ) [NeZero n] (h : 3 ≤ n ∧ n ≤ 7) :
    ∃ c : Triple 2 → Fin n → ZMod 2, ∀ x y, x ≠ y →
      n-1 ≤ distance (cyclicWindows (b := 2) c) x y := by
  obtain ⟨hl, hu⟩ := h
  interval_cases n
  · exact ⟨code g2_3, witness2_3⟩
  · exact ⟨code g2_4, witness2_4⟩
  · exact ⟨code g2_5, witness2_5⟩
  · exact ⟨code g2_6, witness2_6⟩
  · exact ⟨code g2_7, witness2_7⟩

/-- Every length in the small optimal interval is attained over the ternary alphabet. -/
theorem ternary_small_interval (n : ℕ) [NeZero n] (h : 3 ≤ n ∧ n ≤ 13) :
    ∃ c : Triple 3 → Fin n → ZMod 3, ∀ x y, x ≠ y →
      n-1 ≤ distance (cyclicWindows (b := 2) c) x y := by
  obtain ⟨hl, hu⟩ := h
  interval_cases n
  · exact ⟨code g3_3, witness3_3⟩
  · exact ⟨code g3_4, witness3_4⟩
  · exact ⟨code g3_5, witness3_5⟩
  · exact ⟨code g3_6, witness3_6⟩
  · exact ⟨code g3_7, witness3_7⟩
  · exact ⟨code g3_8, witness3_8⟩
  · exact ⟨code g3_9, witness3_9⟩
  · exact ⟨code g3_10, witness3_10⟩
  · exact ⟨code g3_11, witness3_11⟩
  · exact ⟨code g3_12, witness3_12⟩
  · exact ⟨code g3_13, witness3_13⟩

def g5_3 : Fin 3 → Triple 5 := ![(0,1,1),(1,4,4),(2,1,0)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem witness5_3 : ∀ x y : Triple 5, x ≠ y →
    2 ≤ distance (cyclicWindows (b := 2) (code g5_3)) x y := by
  apply distance_of_weight
  decide

def g5_4 : Fin 4 → Triple 5 := ![(4,0,0),(0,0,4),(0,1,2),(3,4,1)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem witness5_4 : ∀ x y : Triple 5, x ≠ y →
    3 ≤ distance (cyclicWindows (b := 2) (code g5_4)) x y := by
  apply distance_of_weight
  decide

def g5_5 : Fin 5 → Triple 5 := ![(0,4,0),(0,0,1),(3,0,4),(1,4,0),(4,0,4)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem witness5_5 : ∀ x y : Triple 5, x ≠ y →
    4 ≤ distance (cyclicWindows (b := 2) (code g5_5)) x y := by
  apply distance_of_weight
  decide

def g5_6 : Fin 6 → Triple 5 := ![(1,2,0),(2,2,4),(4,0,4),(1,1,1),(1,4,4),(3,3,2)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem witness5_6 : ∀ x y : Triple 5, x ≠ y →
    5 ≤ distance (cyclicWindows (b := 2) (code g5_6)) x y := by
  apply distance_of_weight
  decide

def g5_7 : Fin 7 → Triple 5 := ![(4,2,1),(2,3,4),(2,3,1),(0,4,1),(1,4,4),(2,4,0),(1,2,2)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem witness5_7 : ∀ x y : Triple 5, x ≠ y →
    6 ≤ distance (cyclicWindows (b := 2) (code g5_7)) x y := by
  apply distance_of_weight
  decide

def g5_8 : Fin 8 → Triple 5 := ![(0,4,0),(3,1,0),(1,1,1),(0,4,4),(4,4,2),(0,2,0),(2,3,3),(2,4,2)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem witness5_8 : ∀ x y : Triple 5, x ≠ y →
    7 ≤ distance (cyclicWindows (b := 2) (code g5_8)) x y := by
  apply distance_of_weight
  decide

def g5_9 : Fin 9 → Triple 5 := ![(0,3,1),(1,2,4),(2,0,4),(3,3,3),(2,0,2),(1,4,4),(2,3,4),(0,4,0),(2,1,1)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem witness5_9 : ∀ x y : Triple 5, x ≠ y →
    8 ≤ distance (cyclicWindows (b := 2) (code g5_9)) x y := by
  apply distance_of_weight
  decide

def g5_10 : Fin 10 → Triple 5 := ![(3,4,0),(2,3,2),(1,3,1),(2,2,4),(3,2,2),(0,4,0),(1,1,0),(2,1,2),(3,3,4),(1,2,3)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem witness5_10 : ∀ x y : Triple 5, x ≠ y →
    9 ≤ distance (cyclicWindows (b := 2) (code g5_10)) x y := by
  apply distance_of_weight
  decide

def g5_11 : Fin 11 → Triple 5 := ![(0,2,0),(3,2,1),(0,3,4),(1,0,2),(4,1,0),(1,1,3),(0,0,1),(1,0,4),(1,2,3),(3,4,2),(2,1,2)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem witness5_11 : ∀ x y : Triple 5, x ≠ y →
    10 ≤ distance (cyclicWindows (b := 2) (code g5_11)) x y := by
  apply distance_of_weight
  decide

def g5_12 : Fin 12 → Triple 5 := ![(4,1,1),(4,4,4),(4,2,0),(0,2,1),(2,3,4),(0,1,1),(2,3,2),(3,1,3),(1,1,2),(1,3,2),(3,3,4),(3,4,3)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem witness5_12 : ∀ x y : Triple 5, x ≠ y →
    11 ≤ distance (cyclicWindows (b := 2) (code g5_12)) x y := by
  apply distance_of_weight
  decide

def g5_13 : Fin 13 → Triple 5 := ![(1,4,0),(0,1,1),(4,4,1),(2,3,1),(3,4,1),(1,2,2),(0,0,2),(3,3,4),(0,2,2),(0,2,0),(3,0,4),(0,2,4),(3,3,3)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem witness5_13 : ∀ x y : Triple 5, x ≠ y →
    12 ≤ distance (cyclicWindows (b := 2) (code g5_13)) x y := by
  apply distance_of_weight
  decide

def g5_14 : Fin 14 → Triple 5 := ![(1,2,1),(4,0,0),(3,2,4),(3,1,0),(4,0,1),(0,2,4),(4,0,4),(4,4,3),(0,0,4),(3,4,3),(4,3,3),(2,0,1),(2,3,1),(3,2,2)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem witness5_14 : ∀ x y : Triple 5, x ≠ y →
    13 ≤ distance (cyclicWindows (b := 2) (code g5_14)) x y := by
  apply distance_of_weight
  decide

def g5_15 : Fin 15 → Triple 5 := ![(3,2,2),(1,0,2),(0,3,1),(2,0,0),(3,4,4),(3,0,4),(2,4,4),(0,1,3),(2,0,1),(1,0,4),(4,2,1),(0,2,2),(2,0,4),(0,2,3),(0,1,2)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem witness5_15 : ∀ x y : Triple 5, x ≠ y →
    14 ≤ distance (cyclicWindows (b := 2) (code g5_15)) x y := by
  apply distance_of_weight
  decide

def g5_16 : Fin 16 → Triple 5 := ![(0,3,0),(0,2,1),(4,3,4),(4,3,1),(1,4,1),(2,1,4),(1,3,1),(0,2,4),(2,3,4),(1,2,0),(2,2,4),(3,0,3),(2,1,1),(2,4,4),(1,4,0),(3,4,4)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem witness5_16 : ∀ x y : Triple 5, x ≠ y →
    15 ≤ distance (cyclicWindows (b := 2) (code g5_16)) x y := by
  apply distance_of_weight
  decide

def g5_17 : Fin 17 → Triple 5 := ![(4,2,4),(4,4,2),(4,3,1),(4,1,3),(2,4,0),(4,4,2),(3,3,0),(2,4,1),(2,1,4),(3,0,1),(3,1,3),(1,3,2),(2,3,0),(3,2,4),(4,2,2),(2,4,0),(2,3,1)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem witness5_17 : ∀ x y : Triple 5, x ≠ y →
    16 ≤ distance (cyclicWindows (b := 2) (code g5_17)) x y := by
  apply distance_of_weight
  decide

def g5_18 : Fin 18 → Triple 5 := ![(1,1,0),(0,2,4),(4,1,3),(3,2,0),(1,1,1),(2,3,1),(3,3,2),(0,1,0),(0,3,1),(1,2,4),(1,2,1),(0,3,4),(2,3,3),(4,3,0),(3,0,2),(3,4,1),(4,1,4),(3,4,0)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem witness5_18 : ∀ x y : Triple 5, x ≠ y →
    17 ≤ distance (cyclicWindows (b := 2) (code g5_18)) x y := by
  apply distance_of_weight
  decide

def g5_19 : Fin 19 → Triple 5 := ![(2,2,1),(1,4,4),(4,1,2),(1,0,1),(0,0,4),(4,4,1),(1,3,4),(3,1,1),(4,4,3),(0,3,2),(0,0,2),(4,3,0),(1,1,1),(0,4,4),(4,1,4),(3,4,4),(4,3,4),(0,4,0),(4,1,0)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem witness5_19 : ∀ x y : Triple 5, x ≠ y →
    18 ≤ distance (cyclicWindows (b := 2) (code g5_19)) x y := by
  apply distance_of_weight
  decide

def g5_20 : Fin 20 → Triple 5 := ![(0,3,2),(0,1,0),(1,3,1),(2,4,4),(1,4,2),(1,2,0),(3,3,1),(1,2,4),(1,0,4),(3,2,4),(0,2,1),(3,3,4),(4,3,1),(2,1,1),(1,0,0),(1,1,0),(3,1,4),(3,3,3),(2,3,0),(3,2,2)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem witness5_20 : ∀ x y : Triple 5, x ≠ y →
    19 ≤ distance (cyclicWindows (b := 2) (code g5_20)) x y := by
  apply distance_of_weight
  decide

def g5_21 : Fin 21 → Triple 5 := ![(4,1,0),(4,0,3),(4,2,4),(0,0,1),(3,3,1),(0,2,4),(0,1,1),(1,1,2),(3,2,2),(0,3,0),(4,2,2),(4,0,1),(0,2,4),(2,2,1),(1,0,2),(1,4,2),(0,1,1),(2,4,4),(0,4,1),(1,2,0),(1,2,4)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem witness5_21 : ∀ x y : Triple 5, x ≠ y →
    20 ≤ distance (cyclicWindows (b := 2) (code g5_21)) x y := by
  apply distance_of_weight
  decide

def g5_22 : Fin 22 → Triple 5 := ![(4,2,1),(3,4,4),(3,0,2),(3,3,0),(1,4,1),(4,0,4),(0,4,1),(0,0,4),(3,3,0),(3,1,4),(3,3,3),(3,0,4),(1,1,3),(4,0,3),(1,2,1),(2,3,4),(0,0,1),(1,0,0),(0,1,0),(4,1,1),(2,0,0),(0,1,4)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem witness5_22 : ∀ x y : Triple 5, x ≠ y →
    21 ≤ distance (cyclicWindows (b := 2) (code g5_22)) x y := by
  apply distance_of_weight
  decide

def g5_23 : Fin 23 → Triple 5 := ![(1,2,4),(2,2,1),(3,3,2),(0,3,1),(3,4,1),(0,1,4),(3,4,4),(3,4,0),(3,1,0),(0,0,3),(0,4,0),(4,1,1),(3,2,1),(2,0,1),(4,2,0),(4,4,4),(3,4,2),(2,0,1),(0,1,0),(3,4,1),(3,2,0),(2,2,1),(4,0,0)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem witness5_23 : ∀ x y : Triple 5, x ≠ y →
    22 ≤ distance (cyclicWindows (b := 2) (code g5_23)) x y := by
  apply distance_of_weight
  decide

def g5_24 : Fin 24 → Triple 5 := ![(1,4,4),(1,1,3),(4,0,2),(2,3,4),(0,0,3),(3,3,4),(3,0,1),(1,0,4),(3,4,3),(0,1,3),(4,2,2),(4,3,1),(4,2,1),(0,3,4),(0,1,1),(2,4,4),(3,0,3),(2,4,1),(4,1,4),(0,2,4),(4,0,1),(4,4,0),(4,0,0),(2,2,4)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem witness5_24 : ∀ x y : Triple 5, x ≠ y →
    23 ≤ distance (cyclicWindows (b := 2) (code g5_24)) x y := by
  apply distance_of_weight
  decide

def g5_25 : Fin 25 → Triple 5 := ![(0,2,4),(4,4,0),(2,1,1),(1,4,4),(1,0,3),(4,1,0),(1,2,1),(1,0,0),(2,1,0),(1,3,1),(3,1,4),(0,2,4),(1,0,1),(0,4,2),(0,0,2),(4,3,3),(2,1,4),(4,1,2),(1,4,4),(4,0,1),(0,4,1),(1,3,4),(3,1,4),(3,3,4),(3,3,1)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem witness5_25 : ∀ x y : Triple 5, x ≠ y →
    24 ≤ distance (cyclicWindows (b := 2) (code g5_25)) x y := by
  apply distance_of_weight
  decide

def g5_26 : Fin 26 → Triple 5 := ![(3,0,1),(4,4,1),(2,0,1),(4,2,0),(3,3,3),(1,4,0),(0,1,0),(3,2,3),(3,0,1),(4,0,4),(4,4,2),(0,0,3),(3,1,2),(0,2,3),(3,2,4),(1,4,1),(2,1,1),(1,3,1),(0,2,4),(0,4,0),(1,4,4),(1,1,0),(1,2,1),(0,3,4),(4,1,2),(0,1,0)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem witness5_26 : ∀ x y : Triple 5, x ≠ y →
    25 ≤ distance (cyclicWindows (b := 2) (code g5_26)) x y := by
  apply distance_of_weight
  decide

def g5_27 : Fin 27 → Triple 5 := ![(1,4,0),(2,1,1),(1,4,4),(1,3,4),(3,2,3),(1,1,2),(0,0,4),(3,4,0),(3,1,4),(2,4,0),(4,1,0),(2,4,3),(2,1,1),(4,4,2),(3,2,2),(4,3,2),(3,3,1),(3,0,0),(2,0,4),(3,2,1),(3,0,0),(0,1,4),(2,3,1),(0,4,2),(0,4,4),(4,3,4),(0,2,3)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem witness5_27 : ∀ x y : Triple 5, x ≠ y →
    26 ≤ distance (cyclicWindows (b := 2) (code g5_27)) x y := by
  apply distance_of_weight
  decide

def g5_28 : Fin 28 → Triple 5 := ![(2,2,2),(1,1,2),(3,1,4),(0,4,0),(1,3,1),(1,4,0),(1,1,4),(0,1,0),(0,3,4),(4,4,0),(0,1,0),(4,1,3),(0,3,1),(2,0,1),(2,0,0),(4,2,4),(0,0,3),(1,4,3),(0,1,1),(4,4,4),(4,0,2),(3,4,0),(2,4,4),(2,4,1),(4,1,4),(4,3,0),(3,2,1),(1,3,4)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem witness5_28 : ∀ x y : Triple 5, x ≠ y →
    27 ≤ distance (cyclicWindows (b := 2) (code g5_28)) x y := by
  apply distance_of_weight
  decide

def g5_29 : Fin 29 → Triple 5 := ![(0,3,0),(0,0,1),(1,0,0),(3,1,4),(4,1,0),(2,2,2),(3,1,4),(4,3,1),(0,2,4),(2,1,1),(0,2,1),(1,3,4),(4,2,0),(1,1,2),(2,4,4),(2,2,0),(1,4,3),(1,1,1),(2,4,4),(3,4,0),(3,1,0),(1,4,4),(1,4,0),(4,2,4),(4,0,4),(1,2,4),(0,4,4),(2,1,2),(2,4,1)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem witness5_29 : ∀ x y : Triple 5, x ≠ y →
    28 ≤ distance (cyclicWindows (b := 2) (code g5_29)) x y := by
  apply distance_of_weight
  decide

def g5_30 : Fin 30 → Triple 5 := ![(1,4,1),(0,1,4),(2,4,0),(2,0,1),(4,1,1),(2,1,2),(3,1,1),(1,0,0),(4,0,4),(1,3,1),(3,2,4),(2,2,3),(1,4,0),(3,0,4),(4,4,2),(1,3,2),(4,4,0),(4,0,0),(1,3,4),(0,4,4),(0,1,4),(2,3,4),(3,0,2),(1,1,4),(0,0,2),(3,2,3),(3,1,1),(4,0,3),(1,2,4),(2,4,0)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem witness5_30 : ∀ x y : Triple 5, x ≠ y →
    29 ≤ distance (cyclicWindows (b := 2) (code g5_30)) x y := by
  apply distance_of_weight
  decide

def g5_31 : Fin 31 → Triple 5 := ![(3,0,2),(3,2,1),(0,1,4),(2,2,4),(0,1,3),(0,0,1),(1,4,1),(2,1,4),(1,1,0),(2,2,2),(0,4,2),(3,1,1),(1,1,0),(4,1,1),(4,0,0),(2,3,4),(2,2,3),(0,3,0),(2,3,1),(0,2,4),(2,2,1),(4,0,3),(2,3,0),(4,2,1),(1,2,0),(0,0,1),(2,1,2),(0,4,0),(4,0,0),(2,0,4),(3,1,1)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem witness5_31 : ∀ x y : Triple 5, x ≠ y →
    30 ≤ distance (cyclicWindows (b := 2) (code g5_31)) x y := by
  apply distance_of_weight
  decide

theorem quinary_small_interval (n : ℕ) [NeZero n] (h : 3 ≤ n ∧ n ≤ 31) :
    ∃ c : Triple 5 → Fin n → ZMod 5, ∀ x y, x ≠ y →
      n-1 ≤ distance (cyclicWindows (b := 2) c) x y := by
  obtain ⟨hl, hu⟩ := h
  interval_cases n
  · exact ⟨code g5_3, witness5_3⟩
  · exact ⟨code g5_4, witness5_4⟩
  · exact ⟨code g5_5, witness5_5⟩
  · exact ⟨code g5_6, witness5_6⟩
  · exact ⟨code g5_7, witness5_7⟩
  · exact ⟨code g5_8, witness5_8⟩
  · exact ⟨code g5_9, witness5_9⟩
  · exact ⟨code g5_10, witness5_10⟩
  · exact ⟨code g5_11, witness5_11⟩
  · exact ⟨code g5_12, witness5_12⟩
  · exact ⟨code g5_13, witness5_13⟩
  · exact ⟨code g5_14, witness5_14⟩
  · exact ⟨code g5_15, witness5_15⟩
  · exact ⟨code g5_16, witness5_16⟩
  · exact ⟨code g5_17, witness5_17⟩
  · exact ⟨code g5_18, witness5_18⟩
  · exact ⟨code g5_19, witness5_19⟩
  · exact ⟨code g5_20, witness5_20⟩
  · exact ⟨code g5_21, witness5_21⟩
  · exact ⟨code g5_22, witness5_22⟩
  · exact ⟨code g5_23, witness5_23⟩
  · exact ⟨code g5_24, witness5_24⟩
  · exact ⟨code g5_25, witness5_25⟩
  · exact ⟨code g5_26, witness5_26⟩
  · exact ⟨code g5_27, witness5_27⟩
  · exact ⟨code g5_28, witness5_28⟩
  · exact ⟨code g5_29, witness5_29⟩
  · exact ⟨code g5_30, witness5_30⟩
  · exact ⟨code g5_31, witness5_31⟩


theorem injective_of_distance {C A : Type*} [Fintype C] [DecidableEq A]
    {n : ℕ} [NeZero n] (c : C → Fin n → A) (d : ℕ) (hd : 0 < d)
    (h : ∀ x y, x ≠ y → d ≤ distance (cyclicWindows (b := 2) c) x y) :
    Function.Injective c := by
  intro x y he
  by_contra hne
  have hh := h x y hne
  have hw : cyclicWindows (b := 2) c x = cyclicWindows (b := 2) c y := by
    funext i j
    exact congrFun he _
  simp [distance, hw] at hh
  omega

theorem triple_card (q : ℕ) [NeZero q] :
    Fintype.card (Triple q) = q ^ 3 := by
  simp [Triple, ZMod.card, pow_succ, Nat.mul_comm]

end FiniteGeometry.PairCodes
