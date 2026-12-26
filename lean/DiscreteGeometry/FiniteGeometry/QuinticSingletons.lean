import FiniteGeometry.PrimeSingletons

namespace FiniteGeometry.QuinticSingletons
open Finset
open scoped BigOperators

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

abbrev Point := Fin 3 → ZMod 5

def bases : Fin 22 → Point := ![
  ![1,4,0],
  ![0,0,4],
  ![2,0,4],
  ![4,0,0],
  ![3,0,3],
  ![0,3,1],
  ![0,1,2],
  ![0,0,0],
  ![0,2,0],
  ![0,1,3],
  ![0,1,0],
  ![0,3,0],
  ![0,4,3],
  ![0,0,2],
  ![0,0,3],
  ![0,2,3],
  ![0,3,3],
  ![0,4,2],
  ![0,3,2],
  ![0,2,1],
  ![0,4,1],
  ![0,1,1]]

def directions : Fin 22 → Point := ![
  ![0,0,1],
  ![0,1,0],
  ![0,1,1],
  ![0,1,2],
  ![0,1,4],
  ![1,0,1],
  ![1,0,2],
  ![1,0,3],
  ![1,0,4],
  ![1,1,4],
  ![1,2,1],
  ![1,2,2],
  ![1,2,3],
  ![1,2,4],
  ![1,3,0],
  ![1,3,1],
  ![1,3,2],
  ![1,3,3],
  ![1,4,1],
  ![1,4,2],
  ![1,4,3],
  ![1,4,4]]

def singletons : Finset Point :=
  {![0,0,1], ![0,2,2], ![0,4,0], ![1,0,1], ![1,1,2], ![1,3,0], ![2,1,2], ![2,2,0], ![2,4,1], ![3,0,1], ![3,2,0], ![3,3,2], ![4,1,1], ![4,3,2], ![4,4,0]}

def noLine (S : Finset Point) : Prop :=
  ∀ a b : Point, a ≠ b →
    ¬ Finset.univ.image (fun t : ZMod 5 => fun i => a i + t*(b i-a i)) ⊆ S

def crossesPlanes (p v : Fin 22 → Point) : Prop :=
  ∀ a : Point, a ≠ 0 → ∀ c : ZMod 5,
    ∃ j : Fin 22, ∃! t : ZMod 5, ∑ i, a i*(p j i+t*v j i)=c

def pointCode (x : Point) : ℕ := 25*(x 0).val+5*(x 1).val+(x 2).val

theorem pointCode_injective : Function.Injective pointCode := by
  intro x y h
  have hx0 := (x 0).val_lt
  have hx1 := (x 1).val_lt
  have hx2 := (x 2).val_lt
  have hy0 := (y 0).val_lt
  have hy1 := (y 1).val_lt
  have hy2 := (y 2).val_lt
  unfold pointCode at h
  funext i
  fin_cases i
  · change x 0 = y 0; apply ZMod.val_injective; omega
  · change x 1 = y 1; apply ZMod.val_injective; omega
  · change x 2 = y 2; apply ZMod.val_injective; omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem partition_bijective :
    Function.Bijective (AffineMoments.partitionMap (S:=singletons) bases directions) := by
  let F := AffineMoments.partitionMap (S:=singletons) bases directions
  let U : Finset ({x // x ∈ singletons} ⊕ (Fin 22 × ZMod 5)) := Finset.univ
  have h : (U.image (pointCode ∘ F)).card = 125 := by decide
  have hdom : U.card = 125 := by decide
  have hcod : (Finset.univ : Finset Point).card = 125 := by decide
  have hcard : (U.image F).card = 125 := by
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
      ¬ Finset.univ.image (fun t : ZMod 5 => fun i => a.val i+t*(b.val i-a.val i)) ⊆ singletons := by decide
  intro a b hab hsub
  have ha : a ∈ singletons := hsub (Finset.mem_image.mpr ⟨0,Finset.mem_univ _,by simp⟩)
  have hb : b ∈ singletons := hsub (Finset.mem_image.mpr ⟨1,Finset.mem_univ _,by ext i; simp⟩)
  exact h ⟨a,ha⟩ ⟨b,hb⟩ hab hsub

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem directions_span :
    ∀ a : Point, a ≠ 0 → ∃ j : Fin 22, ∑ i, a i * directions j i ≠ 0 := by decide

theorem crosses_planes : crossesPlanes bases directions := by
  intro a ha c
  obtain ⟨j,hj⟩ := directions_span a ha
  let A : ZMod 5 := ∑ i, a i * bases j i
  let B : ZMod 5 := ∑ i, a i * directions j i
  have hB : B ≠ 0 := hj
  have hlin (t : ZMod 5) : (∑ i, a i * (bases j i + t * directions j i)) = A + t*B := by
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

theorem singleton_card : singletons.card=15 := by decide

theorem fifteen_optimal :
    (∃ (S : Finset Point) (p v : Fin 22 → Point),
      Function.Bijective (AffineMoments.partitionMap (S:=S) p v) ∧
      noLine S ∧ crossesPlanes p v ∧ S.card=15) ∧
    (∀ (J : Type) [Fintype J] (S : Finset Point) (p v : J → Point),
      Function.Bijective (AffineMoments.partitionMap (S:=S) p v) →
      S.Nonempty → noLine S → 15≤S.card) := by
  refine ⟨⟨singletons,bases,directions,partition_bijective,no_line,crosses_planes,singleton_card⟩,?_⟩
  intro J inst S p v hp hs hn
  exact PrimeSingletons.prime_singletons_card_ge_three_field (q:=5) (by decide) S p v hp hs hn

end FiniteGeometry.QuinticSingletons
