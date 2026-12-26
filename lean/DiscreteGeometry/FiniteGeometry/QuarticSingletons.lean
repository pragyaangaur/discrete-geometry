import FiniteGeometry.AffineMoments
import Mathlib.Algebra.Field.MinimalAxioms

namespace FiniteGeometry.QuarticSingletons
open Finset
open scoped BigOperators

/-- The four-element field with a² = a+1 = b. -/
inductive GF4
  | z | o | a | b
  deriving DecidableEq, Repr

open GF4

instance : Fintype GF4 where
  elems := {z,o,a,b}
  complete x := by cases x <;> decide

def plus : GF4 → GF4 → GF4
  | z, u | u, z => u
  | o,o | a,a | b,b => z
  | o,a | a,o => b
  | o,b | b,o => a
  | a,b | b,a => o

def times : GF4 → GF4 → GF4
  | z,_ | _,z => z
  | o,u | u,o => u
  | a,a => b
  | a,b | b,a => o
  | b,b => a

def inverse : GF4 → GF4
  | z => z
  | o => o
  | a => b
  | b => a

instance : Zero GF4 := ⟨z⟩
instance : One GF4 := ⟨o⟩
instance : Add GF4 := ⟨plus⟩
instance : Mul GF4 := ⟨times⟩
instance : Neg GF4 := ⟨id⟩
instance : Inv GF4 := ⟨inverse⟩

/-- All field axioms checked by finite kernel evaluation. -/
instance : Field GF4 := Field.ofMinimalAxioms GF4
  (by decide) (by decide) (by decide) (by decide) (by decide)
  (by decide) (by decide) (by decide) (by decide) (by decide)

theorem field_card : Fintype.card GF4 = 4 := by decide

abbrev Point := Fin 3 → GF4

def bases : Fin 14 → Point := ![
  ![z,z,a],
  ![z,z,b],
  ![z,o,a],
  ![z,o,b],
  ![z,a,z],
  ![z,a,o],
  ![z,a,a],
  ![z,a,b],
  ![z,b,z],
  ![z,b,o],
  ![z,b,a],
  ![z,b,b],
  ![a,z,o],
  ![b,z,z]]

def directions : Fin 14 → Point := ![
  ![o,b,b],
  ![o,a,o],
  ![o,a,a],
  ![o,b,a],
  ![o,b,a],
  ![o,a,a],
  ![o,o,z],
  ![o,z,b],
  ![o,o,b],
  ![o,b,b],
  ![o,z,o],
  ![o,a,z],
  ![z,o,o],
  ![z,o,o]]

def singletons : Finset Point :=
  {![z,z,z], ![z,z,o], ![z,o,z], ![z,o,o], ![o,z,z], ![o,z,o], ![o,o,z], ![o,o,o]}

def noLine (S : Finset Point) : Prop :=
  ∀ a b : Point, a ≠ b →
    ¬ Finset.univ.image (fun t : GF4 => fun i => a i + t * (b i - a i)) ⊆ S

def crossesPlanes (p v : Fin 14 → Point) : Prop :=
  ∀ a : Point, a ≠ 0 → ∀ c : GF4,
    ∃ j : Fin 14, ∃! t : GF4, ∑ i, a i * (p j i + t * v j i) = c


def code : GF4 → ℕ | z => 0 | o => 1 | a => 2 | b => 3

theorem code_injective : Function.Injective code := by decide

theorem code_lt_four (x : GF4) : code x < 4 := by cases x <;> decide

def pointCode (x : Point) : ℕ := 16 * code (x 0) + 4 * code (x 1) + code (x 2)

theorem pointCode_injective : Function.Injective pointCode := by
  intro x y h
  have hx0 := code_lt_four (x 0)
  have hx1 := code_lt_four (x 1)
  have hx2 := code_lt_four (x 2)
  have hy0 := code_lt_four (y 0)
  have hy1 := code_lt_four (y 1)
  have hy2 := code_lt_four (y 2)
  unfold pointCode at h
  funext i
  fin_cases i
  · change x 0 = y 0; apply code_injective; omega
  · change x 1 = y 1; apply code_injective; omega
  · change x 2 = y 2; apply code_injective; omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem partition_bijective :
    Function.Bijective (AffineMoments.partitionMap (S:=singletons) bases directions) := by
  let F := AffineMoments.partitionMap (S:=singletons) bases directions
  let U : Finset ({x // x ∈ singletons} ⊕ (Fin 14 × GF4)) := Finset.univ
  have h : (U.image (pointCode ∘ F)).card = 64 := by decide
  have hdom : U.card = 64 := by decide
  have hcod : (Finset.univ : Finset Point).card = 64 := by decide
  have hcard : (U.image F).card = 64 := by
    rw [← Finset.card_image_of_injective (U.image F) pointCode_injective,Finset.image_image]
    exact h
  have heq : U.image F = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (hcod.trans hcard.symm).le
  constructor
  · intro x y hxy
    exact (Finset.card_image_iff.mp (hcard.trans hdom.symm))
      (Finset.mem_univ _) (Finset.mem_univ _) hxy
  · intro y
    have hy : y ∈ U.image F := by rw [heq]; exact Finset.mem_univ _
    obtain ⟨x,_,hx⟩ := Finset.mem_image.mp hy
    exact ⟨x,hx⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem no_line : noLine singletons := by
  have h : ∀ a b : {x // x ∈ singletons}, a.val ≠ b.val →
      ¬ Finset.univ.image (fun t : GF4 => fun i => a.val i + t * (b.val i - a.val i)) ⊆ singletons := by decide
  intro a b hab hsub
  have ha : a ∈ singletons := hsub (Finset.mem_image.mpr ⟨0,Finset.mem_univ _,by simp⟩)
  have hb : b ∈ singletons := hsub (Finset.mem_image.mpr ⟨1,Finset.mem_univ _,by ext i; simp⟩)
  exact h ⟨a,ha⟩ ⟨b,hb⟩ hab hsub

theorem directions_span :
    ∀ a : Point, a ≠ 0 → ∃ j : Fin 14, ∑ i, a i * directions j i ≠ 0 := by decide

theorem crosses_planes : crossesPlanes bases directions := by
  intro a ha c
  obtain ⟨j,hj⟩ := directions_span a ha
  let A : GF4 := ∑ i, a i * bases j i
  let B : GF4 := ∑ i, a i * directions j i
  have hB : B ≠ 0 := hj
  have hlin (t : GF4) : (∑ i, a i * (bases j i + t * directions j i)) = A + t*B := by
    simp only [A,B,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    ring
  refine ⟨j,(c-A)/B,?_,?_⟩
  · change (∑ i, a i * (bases j i + ((c-A)/B) * directions j i)) = c
    rw [hlin]
    field_simp
    ring
  · intro t ht
    change (∑ i, a i * (bases j i + t * directions j i)) = c at ht
    rw [hlin] at ht
    apply (eq_div_iff hB).mpr
    linear_combination ht

theorem singleton_card : singletons.card = 8 := by decide

theorem eight_optimal :
    (∃ (S : Finset Point) (p v : Fin 14 → Point),
      Function.Bijective (AffineMoments.partitionMap (S:=S) p v) ∧
      noLine S ∧ crossesPlanes p v ∧ S.card = 8) ∧
    (∀ (J : Type) [Fintype J] (S : Finset Point) (p v : J → Point),
      Function.Bijective (AffineMoments.partitionMap (S:=S) p v) →
      S.Nonempty → noLine S → 8 ≤ S.card) := by
  refine ⟨⟨singletons,bases,directions,partition_bijective,no_line,crosses_planes,
    singleton_card⟩, ?_⟩
  intro J inst S p v hp hs hn
  have h := AffineMoments.no_line_singletons_card_ge_twice_field S p v hp hs hn
  simpa only [field_card] using h

end FiniteGeometry.QuarticSingletons
