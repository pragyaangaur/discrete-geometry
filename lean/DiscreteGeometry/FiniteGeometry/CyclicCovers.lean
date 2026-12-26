import Mathlib.Tactic

namespace FiniteGeometry.CyclicCovers

/-- Every word of length r on the alphabet {0,...,q-1}. -/
def words (q : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | r+1 => (List.range q).flatMap fun a => (words q r).map (a :: ·)

theorem mem_words_iff (q r : ℕ) (w : List ℕ) :
    w ∈ words q r ↔ w.length = r ∧ ∀ a ∈ w, a < q := by
  induction r generalizing w with
  | zero => cases w <;> simp [words]
  | succ r ih =>
    cases w with
    | nil => simp [words]
    | cons a w =>
      simp [words, ih, and_assoc, and_left_comm, and_comm]

/-- A cyclic window of n symbols of a word, beginning at position s. -/
def window (w : List ℕ) (n s : ℕ) : List ℕ :=
  (List.range n).map fun j => w[(s+j) % w.length]!

/-- A direct literal deletion test, over all target words. -/
def check (q n : ℕ) (w : List ℕ) : Bool :=
  let windows := (List.range w.length).map (window w n)
  (words q (n+1)).all fun t => (List.range (n+1)).any fun i => windows.any fun v => decide (v = t.eraseIdx i)

def Covers (q n : ℕ) (w : List ℕ) : Prop :=
  ∀ t : List ℕ, t.length = n+1 → (∀ a ∈ t, a < q) →
    ∃ s < w.length, ∃ i < n+1, window w n s = t.eraseIdx i

theorem check_iff (q n : ℕ) (w : List ℕ) : check q n w = true ↔ Covers q n w := by
  unfold check Covers
  simp only [List.all_eq_true, List.any_eq_true, decide_eq_true_eq,
    List.mem_range, List.mem_map, mem_words_iff]
  constructor
  · intro h t ht ha
    obtain ⟨i, hi, v, ⟨s, hs, he⟩, hv⟩ := h t ⟨ht,ha⟩
    exact ⟨s,hs,i,hi,he.trans hv⟩
  · intro h t ht
    obtain ⟨s,hs,i,hi,he⟩ := h t ht.1 ht.2
    exact ⟨i,hi,window w n s,⟨s,hs,rfl⟩,he⟩

def Valid (q n L : ℕ) (w : List ℕ) : Prop :=
  w.length = L ∧ (∀ a ∈ w, a < q) ∧ Covers q n w

theorem valid_of_check (q n L : ℕ) (w : List ℕ)
    (hw : w ∈ words q L) (h : check q n w = true) : Valid q n L w :=
  ⟨(mem_words_iff q L w).mp hw |>.1, (mem_words_iff q L w).mp hw |>.2,
    (check_iff q n w).mp h⟩

/-- Exhaustion of all lists of a prescribed length, with no symmetry reduction. -/
def search (q n L : ℕ) : Bool := (words q L).any (check q n)

theorem no_valid_of_search_false (q n L : ℕ) (h : search q n L = false) :
    ¬ ∃ w, Valid q n L w := by
  rintro ⟨w,hl,ha,hcov⟩
  have hm := (mem_words_iff q L w).mpr ⟨hl,ha⟩
  have ht : search q n L = true :=
    List.any_eq_true.mpr ⟨w,hm,(check_iff q n w).mpr hcov⟩
  rw [h] at ht
  contradiction

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exists_2_3_6 : ∃ w, Valid 2 3 6 w := by
  exact ⟨[0, 0, 0, 1, 1, 1],valid_of_check _ _ _ _ (by
    apply (mem_words_iff _ _ _).mpr
    decide) (by decide)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exists_2_4_10 : ∃ w, Valid 2 4 10 w := by
  exact ⟨[0, 0, 0, 0, 1, 0, 1, 1, 1, 1],valid_of_check _ _ _ _ (by
    apply (mem_words_iff _ _ _).mpr
    decide) (by decide)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exists_2_5_16 : ∃ w, Valid 2 5 16 w := by
  exact ⟨[0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 1, 1, 0, 1, 1],valid_of_check _ _ _ _ (by
    apply (mem_words_iff _ _ _).mpr
    decide) (by decide)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exists_2_6_28 : ∃ w, Valid 2 6 28 w := by
  exact ⟨[0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1],valid_of_check _ _ _ _ (by
    apply (mem_words_iff _ _ _).mpr
    decide) (by decide)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exists_3_3_15 : ∃ w, Valid 3 3 15 w := by
  exact ⟨[0, 0, 0, 1, 0, 0, 2, 1, 1, 1, 2, 1, 2, 2, 2],valid_of_check _ _ _ _ (by
    apply (mem_words_iff _ _ _).mpr
    decide) (by decide)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minimum_2_3 : (∃ w, Valid 2 3 6 w) ∧
    ∀ L < 6, ¬ ∃ w, Valid 2 3 L w := by
  refine ⟨exists_2_3_6, ?_⟩
  intro L hL
  interval_cases L <;> apply no_valid_of_search_false <;> decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minimum_2_4 : (∃ w, Valid 2 4 10 w) ∧
    ∀ L < 10, ¬ ∃ w, Valid 2 4 L w := by
  refine ⟨exists_2_4_10, ?_⟩
  intro L hL
  interval_cases L <;> apply no_valid_of_search_false <;> decide

end FiniteGeometry.CyclicCovers
