import Mathlib.Tactic
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Sort

/-! Contribution 38: exact small binary insertion coverings via certified hitting-set search. -/
namespace FiniteGeometry.InsertionSearch

def deleteBit (t i : ℕ) : ℕ := t % (2^i) + (t / (2^(i+1))) * 2^i

def deletionLists (n : ℕ) : List (List ℕ) :=
 (List.range (2^(n+1))).map fun t => (List.range (n+1)).map (deleteBit t)

def Covers (n : ℕ) (C : Finset ℕ) : Prop :=
 ∀ t < 2^(n+1), ∃ i < n+1, deleteBit t i ∈ C

def Hits (C : Finset ℕ) (D : List (List ℕ)) : Prop :=
 ∀ d ∈ D, ∃ x ∈ d, x ∈ C

theorem hits_deletions (n : ℕ) (C : Finset ℕ) : Hits C (deletionLists n) ↔ Covers n C := by
 simp only [Hits,deletionLists,Covers,List.mem_map,List.mem_range]
 constructor
 · intro h t ht
   obtain ⟨x,hx,hxc⟩ := h _ ⟨t,ht,rfl⟩
   obtain ⟨i,hi,he⟩ := List.mem_map.mp hx
   exact ⟨i,List.mem_range.mp hi,he ▸ hxc⟩
 · intro h d hd
   obtain ⟨t,ht,rfl⟩ := hd
   obtain ⟨i,hi,hic⟩ := h t ht
   exact ⟨deleteBit t i,List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩,hic⟩

/-- Branch on one member of the first unmet constraint. -/
def search : ℕ → List (List ℕ) → Bool
 | _, [] => true
 | 0, _::_ => false
 | b+1, d::ds => d.any fun x => search b (ds.filter fun s => !s.contains x)

theorem search_complete (b : ℕ) (D : List (List ℕ)) (C : Finset ℕ)
    (hc : C.card ≤ b) (h : Hits C D) : search b D = true := by
 induction b generalizing D C with
 | zero =>
   cases D with
   | nil => rfl
   | cons d ds =>
     obtain ⟨x,_,hx⟩ := h d (by simp)
     have he : C = ∅ := Finset.card_eq_zero.mp (by omega)
     simp [he] at hx
 | succ b ih =>
   cases D with
   | nil => rfl
   | cons d ds =>
     obtain ⟨x,hxd,hxc⟩ := h d (by simp)
     simp only [search,List.any_eq_true]
     refine ⟨x,hxd,?_⟩
     apply ih _ (C.erase x)
     · rw [Finset.card_erase_of_mem hxc]
       omega
     · intro s hs
       have hm := List.mem_filter.mp hs
       obtain ⟨y,hys,hyc⟩ := h s (by simp [hm.1])
       refine ⟨y,hys,Finset.mem_erase.mpr ⟨?_,hyc⟩⟩
       intro he
       subst y
       simpa [hys] using hm.2

def constraintSets (D : List (List ℕ)) : Finset (Finset ℕ) :=
  (D.map List.toFinset).toFinset

theorem hits_iff_constraintSets (D : List (List ℕ)) (C : Finset ℕ) :
    Hits C D ↔ ∀ d ∈ constraintSets D, ∃ x ∈ d, x ∈ C := by
  simp only [Hits, constraintSets, List.mem_toFinset, List.mem_map]
  constructor
  · intro h d hd
    obtain ⟨l,hl,rfl⟩ := hd
    simpa using h l hl
  · intro h l hl
    simpa using h l.toFinset ⟨l,hl,rfl⟩

theorem lower_of_search_false (n b : ℕ) (D : List (List ℕ))
    (heq : constraintSets D = constraintSets (deletionLists n))
    (h : search b D = false) (C : Finset ℕ) (hc : Covers n C) : b < C.card := by
  by_contra! hle
  have hd := (hits_iff_constraintSets (deletionLists n) C).mp ((hits_deletions n C).mpr hc)
  rw [← heq] at hd
  have hh := search_complete b D C hle ((hits_iff_constraintSets D C).mpr hd)
  rw [h] at hh
  contradiction

def D3 : List (List ℕ) :=
  [[0], [7], [0, 1], [0, 4], [1, 3], [3, 7],
   [4, 6], [6, 7], [0, 1, 2], [0, 2, 4], [1, 4, 5], [2, 3, 6],
   [3, 5, 7], [5, 6, 7], [1, 2, 3, 5], [2, 4, 5, 6]]

def D4 : List (List ℕ) :=
  [[0], [15], [0, 1], [0, 8], [1, 3], [3, 7],
   [7, 15], [8, 12], [12, 14], [14, 15], [0, 1, 2], [0, 2, 4],
   [0, 4, 8], [1, 8, 9], [2, 3, 6], [3, 9, 11], [4, 6, 12], [6, 7, 14],
   [7, 11, 15], [9, 12, 13], [11, 13, 15], [13, 14, 15], [1, 2, 3, 5], [1, 4, 5, 9],
   [2, 8, 9, 10], [3, 5, 7, 11], [4, 8, 10, 12], [5, 6, 7, 13], [6, 10, 11, 14], [10, 12, 13, 14],
   [2, 4, 5, 6, 10], [5, 9, 10, 11, 13]]

def D5 : List (List ℕ) :=
  [[0], [31], [0, 1], [0, 16], [1, 3], [3, 7],
   [7, 15], [15, 31], [16, 24], [24, 28], [28, 30], [30, 31],
   [0, 1, 2], [0, 2, 4], [0, 4, 8], [0, 8, 16], [1, 16, 17], [2, 3, 6],
   [3, 17, 19], [4, 6, 12], [6, 7, 14], [7, 19, 23], [8, 12, 24], [12, 14, 28],
   [14, 15, 30], [15, 23, 31], [17, 24, 25], [19, 25, 27], [23, 27, 31], [25, 28, 29],
   [27, 29, 31], [29, 30, 31], [1, 2, 3, 5], [1, 4, 5, 9], [1, 8, 9, 17], [2, 16, 17, 18],
   [3, 5, 7, 11], [3, 9, 11, 19], [4, 16, 18, 20], [5, 6, 7, 13], [6, 18, 19, 22], [7, 11, 15, 23],
   [8, 16, 20, 24], [9, 12, 13, 25], [11, 13, 15, 27], [12, 20, 22, 28], [13, 14, 15, 29], [14, 22, 23, 30],
   [18, 24, 25, 26], [20, 24, 26, 28], [22, 26, 27, 30], [26, 28, 29, 30], [2, 4, 5, 6, 10], [2, 8, 9, 10, 18],
   [4, 8, 10, 12, 20], [5, 17, 18, 19, 21], [6, 10, 11, 14, 22], [9, 17, 20, 21, 25], [10, 12, 13, 14, 26], [11, 19, 21, 23, 27],
   [13, 21, 22, 23, 29], [21, 25, 26, 27, 29], [5, 9, 10, 11, 13, 21], [10, 18, 20, 21, 22, 26]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lower3 (C : Finset ℕ) (h : Covers 3 C) : 4 ≤ C.card := by
 exact lower_of_search_false 3 3 D3 (by decide) (by decide) C h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lower4 (C : Finset ℕ) (h : Covers 4 C) : 6 ≤ C.card := by
 exact lower_of_search_false 4 5 D4 (by decide) (by decide) C h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lower5 (C : Finset ℕ) (h : Covers 5 C) : 12 ≤ C.card := by
 exact lower_of_search_false 5 11 D5 (by decide) (by decide) C h

/-- A code is a set of binary words with the prescribed bit length. -/
def Valid (n : ℕ) (C : Finset ℕ) : Prop :=
  C ⊆ Finset.range (2^n) ∧ Covers n C

theorem valid_of_hits (n : ℕ) (C : Finset ℕ)
    (hb : C ⊆ Finset.range (2^n)) (hc : Hits C (deletionLists n)) : Valid n C :=
  ⟨hb,(hits_deletions n C).mp hc⟩

instance (C : Finset ℕ) (D : List (List ℕ)) : Decidable (Hits C D) := by
  unfold Hits
  infer_instance

def code3 : Finset ℕ := {0,1,6,7}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exists_code3 : ∃ C : Finset ℕ, Valid 3 C ∧ C.card = 4 := by
  refine ⟨code3, valid_of_hits 3 code3 (by decide) (by decide), by decide⟩

theorem minimum3 : (∃ C : Finset ℕ, Valid 3 C ∧ C.card = 4) ∧
    ∀ C : Finset ℕ, Valid 3 C → 4 ≤ C.card :=
  ⟨exists_code3,fun C hc => lower3 C hc.2⟩

def code4 : Finset ℕ := {0,3,6,9,12,15}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exists_code4 : ∃ C : Finset ℕ, Valid 4 C ∧ C.card = 6 := by
  refine ⟨code4, valid_of_hits 4 code4 (by decide) (by decide), by decide⟩

theorem minimum4 : (∃ C : Finset ℕ, Valid 4 C ∧ C.card = 6) ∧
    ∀ C : Finset ℕ, Valid 4 C → 6 ≤ C.card :=
  ⟨exists_code4,fun C hc => lower4 C hc.2⟩

def code5 : Finset ℕ := {0,1,2,7,11,12,19,20,24,29,30,31}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exists_code5 : ∃ C : Finset ℕ, Valid 5 C ∧ C.card = 12 := by
  refine ⟨code5, valid_of_hits 5 code5 (by decide) (by decide), by decide⟩

theorem minimum5 : (∃ C : Finset ℕ, Valid 5 C ∧ C.card = 12) ∧
    ∀ C : Finset ℕ, Valid 5 C → 12 ≤ C.card :=
  ⟨exists_code5,fun C hc => lower5 C hc.2⟩

def code6 : Finset ℕ := {0,3,6,9,12,15,18,24,27,30,33,36,39,45,48,51,54,57,60,63}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exists_code6 : ∃ C : Finset ℕ, Valid 6 C ∧ C.card = 20 := by
  refine ⟨code6, valid_of_hits 6 code6 (by decide) (by decide), by decide⟩

def code7 : Finset ℕ := {0,1,2,7,11,12,18,24,29,30,31,35,41,42,48,51,55,59,60,67,68,72,77,78,79,83,90,96,97,98,103,107,108,113,114,120,121,125,126,127}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exists_code7 : ∃ C : Finset ℕ, Valid 7 C ∧ C.card = 40 := by
  refine ⟨code7, valid_of_hits 7 code7 (by decide) (by decide), by decide⟩

def code8 : Finset ℕ := {0,3,6,9,12,15,18,24,27,29,30,33,36,39,48,51,54,57,60,63,66,71,72,85,90,96,99,102,105,108,111,113,120,123,126,128,129,135,138,147,150,153,156,159,162,165,168,174,183,186,189,192,195,198,201,204,207,216,219,225,228,231,234,237,240,243,249,252,254,255}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exists_code8 : ∃ C : Finset ℕ, Valid 8 C ∧ C.card = 70 := by
  refine ⟨code8, valid_of_hits 8 code8 (by decide) (by decide), by decide⟩

end FiniteGeometry.InsertionSearch
