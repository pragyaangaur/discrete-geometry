import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Interval
import Mathlib.Data.List.Range
import Mathlib.Tactic

/-! Contribution 19: normalized finite exponent sets with positive-difference
multiplicity at most two. The finite minimum-span problem is separate from
the source's additional orbit-code hypotheses. -/
namespace FiniteGeometry.ExponentSets

/-- Number of ordered pairs `(x,x+d)` of exponents, for a positive `d`. -/
def multiplicity (A : Finset ℕ) (d : ℕ) : ℕ :=
  (A.filter fun x => x+d ∈ A).card

def Good (M : ℕ) (A : Finset ℕ) : Prop :=
  ∀ d ∈ Finset.Icc 1 M, multiplicity A d ≤ 2

instance (M : ℕ) (A : Finset ℕ) : Decidable (Good M A) := by unfold Good; infer_instance

/-- A normalized exponent set of prescribed size and span at most `M`. -/
def Pattern (k M : ℕ) (A : Finset ℕ) : Prop :=
  A.card = k ∧ 0 ∈ A ∧ A ⊆ Finset.range (M+1) ∧ Good M A

instance (k M : ℕ) (A : Finset ℕ) : Decidable (Pattern k M A) := by unfold Pattern; infer_instance

theorem multiplicity_mono {A B : Finset ℕ} (h : A ⊆ B) (d : ℕ) :
    multiplicity A d ≤ multiplicity B d := by
  apply Finset.card_le_card
  intro x hx
  exact Finset.mem_filter.mpr ⟨h (Finset.mem_filter.mp hx).1, h (Finset.mem_filter.mp hx).2⟩

theorem good_mono {A B : Finset ℕ} {M : ℕ} (h : A ⊆ B) (hB : Good M B) : Good M A := by
  intro d hd
  exact (multiplicity_mono h d).trans (hB d hd)

/-- A bounded normalized pattern really satisfies all positive differences,
including those larger than its span. -/
theorem pattern_all_differences {k M : ℕ} {A : Finset ℕ} (hA : Pattern k M A) :
    ∀ d : ℕ, 0 < d → multiplicity A d ≤ 2 := by
  intro d hd
  by_cases hM : d ≤ M
  · exact hA.2.2.2 d (Finset.mem_Icc.mpr ⟨hd,hM⟩)
  · have he : A.filter (fun x => x+d ∈ A) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      have h := Finset.mem_range.mp (hA.2.2.1 (Finset.mem_filter.mp hx).2)
      omega
    simp [multiplicity,he]

/-- Monotone admissibility under a larger span bound. -/
theorem pattern_larger_bound {k M N : ℕ} {A : Finset ℕ} (h : M ≤ N) (hA : Pattern k M A) :
    Pattern k N A := by
  refine ⟨hA.1,hA.2.1,?_ ,?_⟩
  · intro x hx
    have hx' := Finset.mem_range.mp (hA.2.2.1 hx)
    exact Finset.mem_range.mpr (by omega)
  · intro d hd
    exact pattern_all_differences hA d (Finset.mem_Icc.mp hd).1

/-- Bounded recursive search with safe pruning of inadmissible partial sets.
The candidate list structurally decreases in both branches. -/
def search (M : ℕ) : List ℕ → Finset ℕ → ℕ → Bool
  | [], _, k => k == 0
  | x::xs, A, k =>
    if k = 0 then true
    else if xs.length + 1 < k then false
    else if decide (Good M (insert x A)) then
      search M xs (insert x A) (k-1) || search M xs A k
    else search M xs A k

/-- A good completion is never pruned by the search. -/
theorem search_complete {M : ℕ} {B : Finset ℕ} (hBgood : Good M B) (xs : List ℕ)
    (A : Finset ℕ) (k : ℕ) (hAB : A ⊆ B) (hcard : B.card = A.card+k)
    (hrest : ∀ x ∈ B, x ∉ A → x ∈ xs) : search M xs A k = true := by
  classical
  induction xs generalizing A k with
  | nil =>
    have hBA : B ⊆ A := by
      intro x hx
      by_contra h
      exact List.not_mem_nil (hrest x hx h)
    have hEq : B.card = A.card := by rw [Finset.Subset.antisymm hBA hAB]
    have hk : k=0 := by omega
    simp [search,hk]
  | cons x xs ih =>
    by_cases hk : k = 0
    · simp [search,hk]
    have hdiff : B \ A ⊆ (x::xs).toFinset := by
      intro y hy
      have hy' := Finset.mem_sdiff.mp hy
      exact List.mem_toFinset.mpr (hrest y hy'.1 hy'.2)
    have hlength : k ≤ xs.length + 1 := by
      have hle := Finset.card_le_card hdiff
      rw [Finset.card_sdiff_of_subset hAB, hcard, Nat.add_sub_cancel_left] at hle
      exact hle.trans (List.toFinset_card_le _)
    have hprune : ¬ xs.length+1 < k := by omega
    by_cases hxb : x ∈ B ∧ x ∉ A
    · have hi : insert x A ⊆ B := Finset.insert_subset_iff.mpr ⟨hxb.1,hAB⟩
      have hg := good_mono hi hBgood
      have hcard' : B.card = (insert x A).card + (k-1) := by
        rw [Finset.card_insert_of_notMem hxb.2,hcard]
        omega
      have hrest' : ∀ y ∈ B, y ∉ insert x A → y ∈ xs := by
        intro y hy hyn
        have hn : y ∉ A := fun h => hyn (Finset.mem_insert_of_mem h)
        have hne : y ≠ x := fun h => hyn (h ▸ Finset.mem_insert_self _ _)
        exact (List.mem_cons.mp (hrest y hy hn)).resolve_left hne
      have ht := ih (insert x A) (k-1) hi hcard' hrest'
      simp [search,hk,hprune,hg,ht]
    · have hrest' : ∀ y ∈ B, y ∉ A → y ∈ xs := by
        intro y hy hyn
        have hne : y ≠ x := by intro he; exact hxb ⟨he ▸ hy,he ▸ hyn⟩
        exact (List.mem_cons.mp (hrest y hy hyn)).resolve_left hne
      have ht := ih A k hAB hcard hrest'
      simp [search,hk,hprune,ht]

/-- Failure of the bounded search excludes every normalized pattern. -/
theorem no_pattern_of_search_false {k M : ℕ} (hk : 1 ≤ k)
    (hfail : search M (List.range' 1 M) {0} (k-1) = false) :
    ¬ ∃ A : Finset ℕ, Pattern k M A := by
  rintro ⟨A,hA⟩
  have hsub : ({0} : Finset ℕ) ⊆ A := Finset.singleton_subset_iff.mpr hA.2.1
  have hcard : A.card = ({0} : Finset ℕ).card + (k-1) := by
    rw [hA.1,Finset.card_singleton]
    omega
  have hrest : ∀ x ∈ A, x ∉ ({0} : Finset ℕ) → x ∈ List.range' 1 M := by
    intro x hx hn
    have hlt := Finset.mem_range.mp (hA.2.2.1 hx)
    have hpos : x ≠ 0 := by simpa using hn
    exact List.mem_range'.mpr ⟨x-1, by omega, by omega⟩
  have ht := search_complete hA.2.2.2 (List.range' 1 M) {0} (k-1) hsub hcard hrest
  rw [hfail] at ht
  contradiction

/-- A minimum span certificate consists of an explicit good set and a checked
failure at the preceding bound. Monotonicity excludes all smaller spans. -/
theorem min_span {k M : ℕ} (hk : 1 ≤ k) (hM : 1 ≤ M) (A : Finset ℕ)
    (hA : Pattern k M A) (hfail : search (M-1) (List.range' 1 (M-1)) {0} (k-1) = false) :
    (∃ B : Finset ℕ, Pattern k M B) ∧ ∀ N < M, ¬ ∃ B : Finset ℕ, Pattern k N B := by
  refine ⟨⟨A,hA⟩,?_⟩
  intro N hN hB
  obtain ⟨B,hB⟩ := hB
  exact no_pattern_of_search_false hk hfail ⟨B,pattern_larger_bound (by omega) hB⟩


set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem minimum_3 : (∃ A : Finset ℕ, Pattern 3 2 A) ∧
    ∀ N < 2, ¬ ∃ A : Finset ℕ, Pattern 3 N A := by
  apply min_span (by decide) (by decide) ({0,1,2} : Finset ℕ)
  · decide
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem minimum_4 : (∃ A : Finset ℕ, Pattern 4 4 A) ∧
    ∀ N < 4, ¬ ∃ A : Finset ℕ, Pattern 4 N A := by
  apply min_span (by decide) (by decide) ({0,1,2,4} : Finset ℕ)
  · decide
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem minimum_5 : (∃ A : Finset ℕ, Pattern 5 6 A) ∧
    ∀ N < 6, ¬ ∃ A : Finset ℕ, Pattern 5 N A := by
  apply min_span (by decide) (by decide) ({0,1,3,5,6} : Finset ℕ)
  · decide
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem minimum_6 : (∃ A : Finset ℕ, Pattern 6 9 A) ∧
    ∀ N < 9, ¬ ∃ A : Finset ℕ, Pattern 6 N A := by
  apply min_span (by decide) (by decide) ({0,1,3,5,8,9} : Finset ℕ)
  · decide
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem minimum_7 : (∃ A : Finset ℕ, Pattern 7 13 A) ∧
    ∀ N < 13, ¬ ∃ A : Finset ℕ, Pattern 7 N A := by
  apply min_span (by decide) (by decide) ({0,1,3,7,8,11,13} : Finset ℕ)
  · decide
  · decide

end FiniteGeometry.ExponentSets
