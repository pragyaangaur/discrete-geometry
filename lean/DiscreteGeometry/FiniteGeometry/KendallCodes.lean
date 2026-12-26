import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic

namespace FiniteGeometry.KendallCodes

abbrev Word (n : ℕ) := Fin n → Fin n

/-- A word maps a symbol to its position. One ordered orientation is counted
for each unordered symbol pair whose order differs. -/
def distance {n : ℕ} (p q : Word n) : ℕ :=
  (Finset.univ.filter fun ij : Fin n × Fin n => p ij.1 < p ij.2 ∧ q ij.2 < q ij.1).card

def IsCode {n : ℕ} (d : ℕ) (C : Finset (Word n)) : Prop :=
  (∀ p ∈ C, Function.Injective p) ∧ ∀ p ∈ C, ∀ q ∈ C, p ≠ q → d ≤ distance p q

theorem distance_precomp {n : ℕ} (p q : Word n) (e : Equiv.Perm (Fin n)) :
    distance (p ∘ e) (q ∘ e) = distance p q := by
  classical
  let f := (Equiv.prodCongr e e).toEmbedding
  have he : (Finset.univ.filter (fun ij : Fin n × Fin n => p (e ij.1) < p (e ij.2) ∧ q (e ij.2) < q (e ij.1))).map f =
      Finset.univ.filter (fun ij : Fin n × Fin n => p ij.1 < p ij.2 ∧ q ij.2 < q ij.1) := by
    ext x
    simp only [Finset.mem_map,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact hy
    · intro hy
      refine ⟨(e.symm x.1,e.symm x.2),?_,?_⟩
      · simpa using hy
      · simp [f]
  unfold distance
  change (Finset.univ.filter (fun ij : Fin n × Fin n => p (e ij.1) < p (e ij.2) ∧ q (e ij.2) < q (e ij.1))).card = _
  rw [←Finset.card_map f,he]

/-- Normalize a nonempty code by relabeling symbols, preserving its size. -/
theorem normalize {n d : ℕ} (C : Finset (Word n)) (hC : IsCode d C) (hn : C.Nonempty) :
    ∃ D : Finset (Word n), IsCode d D ∧ id ∈ D ∧ D.card = C.card := by
  classical
  obtain ⟨p,hp⟩ := hn
  let e : Equiv.Perm (Fin n) := Equiv.ofBijective p ⟨hC.1 p hp,Finite.injective_iff_surjective.mp (hC.1 p hp)⟩
  let f : Word n → Word n := fun q => q ∘ e.symm
  have hf : Function.Injective f := by
    intro a b h
    funext x
    have he := congrFun h (e x)
    simpa [f] using he
  let D := C.image f
  refine ⟨D,?_,?_,Finset.card_image_of_injective _ hf⟩
  · constructor
    · intro a ha
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ha
      exact (hC.1 u hu).comp e.symm.injective
    · intro a ha b hb hab
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hb
      have huv : u≠v := fun h => hab (congrArg f h)
      change d ≤ distance (u ∘ e.symm) (v ∘ e.symm)
      rw [distance_precomp]
      exact hC.2 u hu v hv huv
  · apply Finset.mem_image.mpr
    refine ⟨p,hp,?_⟩
    funext x
    exact e.apply_symm_apply x

/-- The normalized neighbor constraint is exhaustive. -/
theorem normalized_neighbors {n d : ℕ} (C : Finset (Word n)) (hC : IsCode d C) (hi : id ∈ C) :
    ∀ p ∈ C.erase id, Function.Injective p ∧ d ≤ distance (id : Word n) p := by
  intro p hp
  obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp hp
  exact ⟨hC.1 p hmem,hC.2 id hi p hmem hne.symm⟩

def witness : Finset (Word 7) := {
  ![0, 1, 2, 3, 4, 5, 6],
  ![5, 3, 2, 1, 0, 6, 4],
  ![4, 3, 0, 6, 2, 1, 5],
  ![6, 1, 2, 3, 4, 5, 0],
  ![3, 0, 6, 5, 4, 1, 2],
  ![4, 5, 2, 0, 6, 1, 3],
  ![3, 5, 6, 2, 0, 1, 4],
  ![1, 6, 2, 5, 3, 4, 0]
}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem witness_code : IsCode 11 witness := by
  constructor
  · intro p hp
    have hp' : p ∈ witness := hp
    simp only [witness,Finset.mem_insert,Finset.mem_singleton] at hp'
    rcases hp' with h|h|h|h|h|h|h|h <;> subst p <;> decide
  · have hc : (witness.offDiag.filter fun pq => ¬ 11 ≤ distance pq.1 pq.2) = ∅ := by decide
    intro p hp q hq hne
    by_contra h
    have hm : (p,q) ∈ witness.offDiag.filter (fun pq => ¬ 11 ≤ distance pq.1 pq.2) :=
      Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hp,hq,hne⟩,h⟩
    rw [hc] at hm
    exact Finset.notMem_empty _ hm

theorem witness_card : witness.card = 8 := by decide

theorem exists_eight : ∃ C : Finset (Word 7), IsCode 11 C ∧ C.card = 8 := ⟨witness,witness_code,witness_card⟩


section CliqueCertificate
variable {α : Type*} [DecidableEq α]

def Clique (adj : α → α → Prop) (C : Finset α) : Prop :=
  ∀ x∈C, ∀ y∈C, x≠y → adj x y

/-- A partition into at most k independent classes bounds every clique by k. -/
theorem coloring_bound (adj : α → α → Prop) (S C : Finset α) (k : ℕ)
    (color : α → Fin k) (hc : Clique adj C) (hsub : C⊆S)
    (hcolor : ∀ x∈S, ∀ y∈S, adj x y → color x ≠ color y) : C.card≤k := by
  have hi : Set.InjOn color (C : Set α) := by
    intro x hx y hy he
    by_contra hn
    exact hcolor x (hsub hx) y (hsub hy) (hc x hx y hy hn) he
  rw [←Finset.card_image_iff.mpr hi]
  simpa using Finset.card_le_univ (C.image color)

/-- A candidate clique can be branched on its greatest member in any
 injective ordering of the current vertex set. -/
theorem branch_bound (adj : α → α → Prop) (S C : Finset α) (k : ℕ)
    (order : α → ℕ) (hi : Set.InjOn order (S : Set α))
    (hc : Clique adj C) (hsub : C⊆S)
    (hbranch : ∀ x∈S, ∀ D : Finset α, Clique adj D →
      (∀ y∈D, y∈S ∧ order y < order x ∧ adj x y) → D.card≤k) : C.card≤k+1 := by
  classical
  by_cases h : C.Nonempty
  · obtain ⟨x,hx,hmax⟩ := Finset.exists_max_image C order h
    have hd : Clique adj (C.erase x) := fun y hy z hz hne => hc y (Finset.mem_of_mem_erase hy) z (Finset.mem_of_mem_erase hz) hne
    have he : ∀ y∈C.erase x, y∈S ∧ order y < order x ∧ adj x y := by
      intro y hy
      obtain ⟨hne,hyC⟩ := Finset.mem_erase.mp hy
      refine ⟨hsub hyC,lt_of_le_of_ne (hmax y hyC) (fun hh => hne (hi (hsub hyC) (hsub hx) hh)),hc x hx y hyC hne.symm⟩
    have hb := hbranch x (hsub hx) (C.erase x) hd he
    rw [Finset.card_erase_of_mem hx] at hb
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

end CliqueCertificate

/-- If the normalized neighbor graph has no clique of size at least eight,
then every distance-eleven code has at most eight words. -/
theorem upper_of_normalized
    (h : ∀ D : Finset (Word 7), IsCode 11 D →
      (∀ p∈D, p≠id ∧ 11≤distance (id : Word 7) p) → D.card≤7)
    (C : Finset (Word 7)) (hC : IsCode 11 C) : C.card≤8 := by
  classical
  by_cases hn : C.Nonempty
  · obtain ⟨D,hD,hi,hcard⟩ := normalize C hC hn
    have he : IsCode 11 (D.erase id) := ⟨fun p hp => hD.1 p (Finset.mem_of_mem_erase hp),
      fun p hp q hq hne => hD.2 p (Finset.mem_of_mem_erase hp) q (Finset.mem_of_mem_erase hq) hne⟩
    have hh := h (D.erase id) he (fun p hp => ⟨(Finset.mem_erase.mp hp).1,(normalized_neighbors D hD hi p hp).2⟩)
    rw [Finset.card_erase_of_mem hi,hcard] at hh
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp hn]



end FiniteGeometry.KendallCodes
