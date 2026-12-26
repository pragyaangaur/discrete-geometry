import FiniteGeometry.ScatteredPacking
import FiniteGeometry.HyperplaneNeighbourhoods

open Finset
namespace FiniteGeometry.ScatteredMoments
open ScatteredPacking

variable {P L : Type*} [Fintype L] [DecidableEq P]

theorem square_sum (lines : L → Finset P) (S : Finset P) (R : ℕ)
    (hr : ∀ p : P, (∑ l : L, if p ∈ lines l then 1 else 0 : ℕ) = R)
    (hu : ∀ p r : P, p ≠ r →
      (∑ l : L, if p ∈ lines l ∧ r ∈ lines l then 1 else 0 : ℕ) = 1) :
    (∑ l : L, count lines S l ^ 2) + S.card = S.card * (S.card + R) := by
  classical
  have hc : ∀ l, count lines S l = ∑ p ∈ S, if p ∈ lines l then 1 else 0 := by
    intro l
    rw [count,sum_boole]
    congr 1
  have hs : (∑ l : L, count lines S l ^ 2) = ∑ p ∈ S, ∑ r ∈ S, ∑ l : L,
      if p ∈ lines l ∧ r ∈ lines l then 1 else 0 := by
    simp only [hc,pow_two,sum_mul,mul_sum]
    rw [sum_comm]
    have he : ∀ p r : P, ∀ l : L,
        (if p ∈ lines l then 1 else 0 : ℕ) * (if r ∈ lines l then 1 else 0) =
        (if p ∈ lines l ∧ r ∈ lines l then 1 else 0) := by
      intro p r l
      by_cases hp : p ∈ lines l <;> by_cases hr : r ∈ lines l <;> simp [hp,hr]
    simp only [he]
    apply sum_congr rfl
    intro p hp
    rw [sum_comm]
    apply sum_congr rfl
    intro r hr
    simp only [and_comm]
  rw [hs]
  have hrow : ∀ p ∈ S, (∑ r ∈ S, ∑ l : L,
      if p ∈ lines l ∧ r ∈ lines l then 1 else 0 : ℕ) + 1 = S.card + R := by
    intro p hp
    rw [← sum_erase_add _ _ hp]
    have hdiag : (∑ l : L, if p ∈ lines l ∧ p ∈ lines l then 1 else 0 : ℕ) = R := by
      simpa using hr p
    rw [hdiag]
    have hoff : ∀ r ∈ S.erase p, (∑ l : L,
        if p ∈ lines l ∧ r ∈ lines l then 1 else 0 : ℕ) = 1 := by
      intro r h
      exact hu p r (Ne.symm (mem_erase.mp h).1)
    rw [sum_congr rfl hoff]
    simp only [sum_const, nsmul_eq_mul, mul_one, card_erase_of_mem hp]
    change S.card-1+R+1 = S.card+R
    have hpos : 0 < S.card := card_pos.mpr ⟨p,hp⟩
    omega
  calc
    _ = ∑ p ∈ S, ((∑ r ∈ S, ∑ l : L,
        if p ∈ lines l ∧ r ∈ lines l then 1 else 0 : ℕ) + 1) := by
      rw [sum_add_distrib]
      simp
    _ = _ := by rw [sum_congr rfl hrow]; simp

theorem two_intersections (q : ℕ) (_hq : 2 ≤ q) (lines : L → Finset P) (S : Finset P)
    (hN : Fintype.card L = N q) (hS : S.card = M q)
    (hr : ∀ p : P, (∑ l : L, if p ∈ lines l then 1 else 0 : ℕ) = q^4+1)
    (hu : ∀ p r : P, p ≠ r →
      (∑ l : L, if p ∈ lines l ∧ r ∈ lines l then 1 else 0 : ℕ) = 1)
    (hgap : ∀ l, count lines S l = q+1 ∨ q^2+q+1 ≤ count lines S l) :
    ∀ l, count lines S l = q+1 ∨ count lines S l = q^2+q+1 := by
  classical
  let a : ℤ := (q : ℤ)+1
  let b : ℤ := (q : ℤ)^2+q+1
  let f : L → ℤ := fun l => count lines S l
  have h1 := count_sum lines S (q^4+1) hr
  rw [hS] at h1
  have hs1 : (∑ l : L, f l) = (M q : ℤ)*((q : ℤ)^4+1) := by
    dsimp [f]
    exact_mod_cast h1
  have h2 := square_sum lines S (q^4+1) hr hu
  rw [hS] at h2
  have hs2 : (∑ l : L, f l ^ 2) + (M q : ℤ) =
      (M q : ℤ)*((M q : ℤ)+((q : ℤ)^4+1)) := by
    dsimp [f]
    exact_mod_cast h2
  have hp : ∀ l : L, 0 ≤ (f l-a)*(f l-b) := by
    intro l
    rcases hgap l with h|h
    · have he : f l = a := by dsimp [f,a,b]; exact_mod_cast h
      simp [he]
    · have he : b ≤ f l := by dsimp [f,a,b]; exact_mod_cast h
      have hab : a ≤ b := by dsimp [a,b]; nlinarith [sq_nonneg (q : ℤ)]
      exact mul_nonneg (sub_nonneg.mpr (hab.trans he)) (sub_nonneg.mpr he)
  have hzero : (∑ l : L, (f l-a)*(f l-b)) = 0 := by
    have hexp : ∀ l : L, (f l-a)*(f l-b) = f l^2 - (a+b)*f l + a*b := by
      intro l
      ring
    simp_rw [hexp]
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, hs1, sum_const, card_univ, hN]
    have hs2' : (∑ l : L, f l^2) =
        (M q : ℤ)*((M q : ℤ)+((q : ℤ)^4+1)) - (M q : ℤ) := by linarith
    rw [hs2']
    simp only [nsmul_eq_mul]
    dsimp [M,N,A,a,b]
    ring
  intro l
  have hz : (f l-a)*(f l-b) = 0 := by
    have hh : (f l-a)*(f l-b) ≤ ∑ i : L, (f i-a)*(f i-b) :=
      single_le_sum (fun i _ => hp i) (mem_univ l)
    rw [hzero] at hh
    exact le_antisymm hh (hp l)
  rcases mul_eq_zero.mp hz with h|h
  · left
    have he := sub_eq_zero.mp h
    dsimp [f,a,b] at he
    exact_mod_cast he
  · right
    have he := sub_eq_zero.mp h
    dsimp [f,a,b] at he
    exact_mod_cast he



theorem external_count_sum (lines : L → Finset P) (C : Finset P) (p : P)
    (hp : p ∉ C)
    (hu : ∀ p r : P, p ≠ r →
      (∑ l : L, if p ∈ lines l ∧ r ∈ lines l then 1 else 0 : ℕ) = 1) :
    ∑ l : L, (if p ∈ lines l then count lines C l else 0) = C.card := by
  classical
  have hc : ∀ l, count lines C l = ∑ r ∈ C, if r ∈ lines l then 1 else 0 := by
    intro l
    rw [count,sum_boole]
    congr 1
  have he : ∀ l : L, (if p ∈ lines l then count lines C l else 0) =
      ∑ r ∈ C, if p ∈ lines l ∧ r ∈ lines l then 1 else 0 := by
    intro l
    by_cases h : p ∈ lines l <;> simp [h,hc]
  simp only [he]
  rw [sum_comm]
  have hc' : ∀ r ∈ C, (∑ l : L,
      if p ∈ lines l ∧ r ∈ lines l then 1 else 0 : ℕ) = 1 := by
    intro r hr
    exact hu p r (fun h => hp (h.symm ▸ hr))
  rw [sum_congr rfl hc']
  simp

theorem external_one_secant (s : ℕ) (hs : 0 < s)
    (lines : L → Finset P) (C : Finset P) (p : P)
    (hp : p ∉ C) (hC : C.card = s^2+s+1)
    (hr : (∑ l : L, if p ∈ lines l then 1 else 0 : ℕ) = s^2+1)
    (hu : ∀ p r : P, p ≠ r →
      (∑ l : L, if p ∈ lines l ∧ r ∈ lines l then 1 else 0 : ℕ) = 1)
    (ht : ∀ l, count lines C l = 1 ∨ count lines C l = s+1) :
    (∑ l : L, if p ∈ lines l ∧ count lines C l = s+1 then 1 else 0 : ℕ) = 1 := by
  have hc := external_count_sum lines C p hp hu
  rw [hC] at hc
  have he : ∀ l : L, (if p∈lines l then count lines C l else 0) =
      (if p∈lines l then 1 else 0) +
      s*(if p∈lines l ∧ count lines C l = s+1 then 1 else 0) := by
    intro l
    by_cases h : p∈lines l
    · rcases ht l with h1|h1
      · simp [h,h1]
      · simp [h,h1,Nat.add_comm]
    · simp [h]
  simp_rw [he] at hc
  rw [sum_add_distrib,← mul_sum,hr] at hc
  have hh : s*(∑ l : L, if p∈lines l ∧ count lines C l = s+1 then 1 else 0 : ℕ) = s*1 := by omega
  exact Nat.eq_of_mul_eq_mul_left hs hh

theorem secants_meet_inside [DecidableEq L] (s : ℕ) (hs : 0 < s)
    (lines : L → Finset P) (C : Finset P)
    (hC : C.card = s^2+s+1)
    (hr : ∀ p : P, (∑ l : L, if p∈lines l then 1 else 0 : ℕ) = s^2+1)
    (hu : ∀ p r : P, p ≠ r →
      (∑ l : L, if p ∈ lines l ∧ r ∈ lines l then 1 else 0 : ℕ) = 1)
    (ht : ∀ l, count lines C l = 1 ∨ count lines C l = s+1)
    (l k : L) (hlk : l ≠ k) (hl : count lines C l = s+1) (hk : count lines C k = s+1) :
    lines l ∩ lines k ⊆ C := by
  intro p hp
  by_contra h
  have he := external_one_secant s hs lines C p h hC (hr p) hu ht
  have hle : (∑ j : L, if p∈lines j ∧ count lines C j = s+1 then 1 else 0 : ℕ) ≤ 1 :=
    he.le
  have h1 : (if p∈lines l ∧ count lines C l = s+1 then 1 else 0 : ℕ) ≠ 0 := by
    simp [mem_inter.mp hp |>.1,hl]
  have h2 : (if p∈lines k ∧ count lines C k = s+1 then 1 else 0 : ℕ) ≠ 0 := by
    simp [mem_inter.mp hp |>.2,hk]
  exact hlk ((sum_le_one_iff.mp hle l k (mem_univ _) (mem_univ _) h1 h2).1)


theorem unique_line_of_count (lines : L → Finset P)
    (hu : ∀ p r : P, p ≠ r →
      (∑ l : L, if p ∈ lines l ∧ r ∈ lines l then 1 else 0 : ℕ) = 1)
    (p r : P) (hne : p ≠ r) :
    ∃ l, p∈lines l ∧ r∈lines l ∧ ∀ k, p∈lines k → r∈lines k → k=l := by
  classical
  have h := hu p r hne
  rw [sum_boole] at h
  obtain ⟨l,hl⟩ := card_eq_one.mp h
  have hmem : l ∈ univ.filter (fun k => p∈lines k ∧ r∈lines k) := by rw [hl]; simp
  simp only [mem_filter,mem_univ,true_and] at hmem
  refine ⟨l,hmem.1,hmem.2,?_⟩
  intro k hk1 hk2
  have hk : k ∈ univ.filter (fun k => p∈lines k ∧ r∈lines k) := by simp [hk1,hk2]
  rw [hl] at hk
  exact mem_singleton.mp hk


theorem unique_secant_of_count (s : ℕ) (lines : L → Finset P) (C : Finset P)
    (hu : ∀ p r : P, p ≠ r →
      (∑ l : L, if p ∈ lines l ∧ r ∈ lines l then 1 else 0 : ℕ) = 1)
    (ht : ∀ l, count lines C l = 1 ∨ count lines C l = s+1)
    (p r : P) (hp : p ∈ C) (hr : r ∈ C) (hne : p ≠ r) :
    ∃ l, p∈lines l ∧ r∈lines l ∧ count lines C l = s+1 ∧
      ∀ k, p∈lines k → r∈lines k → k=l := by
  obtain ⟨l,hlp,hlr,huniq⟩ := unique_line_of_count lines hu p r hne
  refine ⟨l,hlp,hlr,?_,huniq⟩
  rcases ht l with h|h
  · have hs : ({p,r} : Finset P) ⊆ C ∩ lines l := by
      intro x hx
      rcases mem_insert.mp hx with rfl|hx
      · exact mem_inter.mpr ⟨hp,hlp⟩
      · have he := mem_singleton.mp hx
        subst x
        exact mem_inter.mpr ⟨hr,hlr⟩
    have hh := card_le_card hs
    rw [card_pair hne,← count] at hh
    omega
  · exact h

theorem subplane_quadrangle (s : ℕ) (hs : 4 ≤ s)
    (lines : L → Finset P) (C : Finset P) (hC : C.card = s^2+s+1)
    (hu : ∀ p r : P, p ≠ r →
      (∑ l : L, if p ∈ lines l ∧ r ∈ lines l then 1 else 0 : ℕ) = 1)
    (ht : ∀ l, count lines C l = 1 ∨ count lines C l = s+1) :
    ∃ a ∈ C, ∃ b ∈ C, ∃ c ∈ C, ∃ d ∈ C,
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ d ≠ a ∧ d ≠ b ∧ d ≠ c ∧
      (∀ l, ¬ (a∈lines l ∧ b∈lines l ∧ c∈lines l)) ∧
      (∀ l, ¬ (a∈lines l ∧ b∈lines l ∧ d∈lines l)) ∧
      (∀ l, ¬ (a∈lines l ∧ c∈lines l ∧ d∈lines l)) ∧
      (∀ l, ¬ (b∈lines l ∧ c∈lines l ∧ d∈lines l)) := by
  classical
  have hgt : 3*(s+1) < C.card := by
    rw [hC]
    nlinarith
  have hnon : 1 < C.card := by omega
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp hnon
  obtain ⟨l,hal,hbl,huniqL⟩ := unique_line_of_count lines hu a b hab
  have hbound : ∀ k, (C ∩ lines k).card ≤ s+1 := by
    intro k
    rcases ht k with h|h <;> unfold count at h <;> omega
  have hcne : ¬ C ⊆ C ∩ lines l := by
    intro hh
    have hle := card_le_card hh
    have hb := hbound l
    omega
  obtain ⟨c,hc,hcl⟩ := not_subset.mp hcne
  have hcL : c ∉ lines l := fun h => hcl (mem_inter.mpr ⟨hc,h⟩)
  have hac : a ≠ c := fun h => hcL (h ▸ hal)
  have hbc : b ≠ c := fun h => hcL (h ▸ hbl)
  obtain ⟨m,ham,hcm,huniqM⟩ := unique_line_of_count lines hu a c hac
  obtain ⟨n,hbn,hcn,huniqN⟩ := unique_line_of_count lines hu b c hbc
  let T := (C ∩ lines l) ∪ (C ∩ lines m) ∪ (C ∩ lines n)
  have hT : T.card ≤ 3*(s+1) := by
    have h₁ := card_union_le (C ∩ lines l) (C ∩ lines m)
    have h₂ := card_union_le ((C ∩ lines l) ∪ (C ∩ lines m)) (C ∩ lines n)
    dsimp [T]
    have hl := hbound l
    have hm := hbound m
    have hn := hbound n
    omega
  have hnd : ¬ C ⊆ T := by
    intro hh
    have hle := card_le_card hh
    omega
  obtain ⟨d,hd,hdT⟩ := not_subset.mp hnd
  have hdL : d ∉ lines l := fun h => hdT (by simp [T,hd,h])
  have hdM : d ∉ lines m := fun h => hdT (by simp [T,hd,h])
  have hdN : d ∉ lines n := fun h => hdT (by simp [T,hd,h])
  refine ⟨a,ha,b,hb,c,hc,d,hd,hab,hac,hbc,
    fun h => hdL (h.symm ▸ hal),fun h => hdL (h.symm ▸ hbl),
    fun h => hdM (h.symm ▸ hcm),?_,?_,?_,?_⟩
  · intro k h
    have he := huniqL k h.1 h.2.1
    exact hcL (he ▸ h.2.2)
  · intro k h
    have he := huniqL k h.1 h.2.1
    exact hdL (he ▸ h.2.2)
  · intro k h
    have he := huniqM k h.1 h.2.1
    exact hdM (he ▸ h.2.2)
  · intro k h
    have he := huniqN k h.1 h.2.1
    exact hdN (he ▸ h.2.2)

noncomputable section Geometry
open Module Projectivization
open FiniteGeometry.HyperplaneNeighbourhoods (pointsIn mem_pointsIn pointsIn_card)
open FiniteGeometry.QGraphSpectral (pointNumber)

variable {F K V : Type*} [Field F] [Field K] [Fintype F] [Fintype K]
    [Algebra F K] [AddCommGroup V] [Module F V] [Module K V]
    [IsScalarTower F K V] [Finite V] [FiniteDimensional F V] [FiniteDimensional K V]

local instance : Fintype (Projectivization F V) := Fintype.ofFinite _
local instance : Fintype (Projectivization K V) := Fintype.ofFinite _
local instance : DecidableEq (Projectivization F V) := Classical.decEq _
local instance : DecidableEq (Projectivization K V) := Classical.decEq _

def coarsen (p : Projectivization F V) : Projectivization K V :=
  p.lift (fun v => Projectivization.mk K v.val v.property) (by
    intro a b t hab
    apply (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr
    exact ⟨algebraMap F K t, by simpa [IsScalarTower.algebraMap_smul] using hab.symm⟩)

omit [Fintype F] [Fintype K] [Finite V] [FiniteDimensional F V] [FiniteDimensional K V] in
theorem coarsen_mk (v : V) (hv : v ≠ 0) :
    coarsen (Projectivization.mk F v hv) = Projectivization.mk K v hv := rfl

omit [Fintype F] [Fintype K] [Finite V] [FiniteDimensional F V] [FiniteDimensional K V] in
theorem coarsen_le_iff (p : Projectivization F V) (W : Submodule K V) :
    (coarsen p).submodule ≤ W ↔ p.submodule ≤ W.restrictScalars F := by
  induction p using Projectivization.ind with
  | h v hv =>
    rw [coarsen_mk,submodule_mk,submodule_mk,
      Submodule.span_singleton_le_iff_mem,Submodule.span_singleton_le_iff_mem]
    rfl

def Scattered (U : Submodule F V) : Prop :=
  ∀ p : Projectivization K V, finrank F (U ⊓ p.submodule.restrictScalars F : Submodule F V) ≤ 1

omit [Fintype K] [FiniteDimensional K V] in
theorem coarsen_injective_on (U : Submodule F V) (hU : Scattered (K := K) U) :
    Set.InjOn (coarsen (K := K)) (↑(pointsIn U) : Set (Projectivization F V)) := by
  intro p hp r hr he
  simp only [Finset.mem_coe, mem_pointsIn] at hp hr
  have hpp : p.submodule ≤ (coarsen p : Projectivization K V).submodule.restrictScalars F :=
    (coarsen_le_iff p _).mp le_rfl
  have hrr : r.submodule ≤ (coarsen p : Projectivization K V).submodule.restrictScalars F :=
    (coarsen_le_iff r _).mp (by rw [he])
  have hp' := le_inf hp hpp
  have hr' := le_inf hr hrr
  have hdim := hU (coarsen p)
  have hEqP : p.submodule = U ⊓ (coarsen (K := K) p).submodule.restrictScalars F := by
    by_contra hh
    have hlt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hp' hh)
    rw [p.finrank_submodule] at hlt
    omega
  have hEqR : r.submodule = U ⊓ (coarsen (K := K) p).submodule.restrictScalars F := by
    by_contra hh
    have hlt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hr' hh)
    rw [r.finrank_submodule] at hlt
    omega
  exact Projectivization.submodule_injective (hEqP.trans hEqR.symm)

def linearSet (U : Submodule F V) : Finset (Projectivization K V) :=
  (pointsIn U).image coarsen

omit [Fintype K] [FiniteDimensional K V] in
theorem linearSet_card (U : Submodule F V) (hU : Scattered (K := K) U) :
    (linearSet (K := K) U).card = pointNumber (Fintype.card F) (finrank F U) := by
  rw [linearSet,card_image_of_injOn (coarsen_injective_on U hU),pointsIn_card]

theorem linearSet_inter (U : Submodule F V) (W : Submodule K V) :
    linearSet U ∩ pointsIn W = linearSet (U ⊓ W.restrictScalars F) := by
  ext p
  simp only [linearSet,mem_inter,mem_image,mem_pointsIn]
  constructor
  · rintro ⟨⟨r,hr,rfl⟩,hp⟩
    exact ⟨r,le_inf hr ((coarsen_le_iff r W).mp hp),rfl⟩
  · rintro ⟨r,hr,rfl⟩
    exact ⟨⟨r,hr.trans inf_le_left,rfl⟩,(coarsen_le_iff r W).mpr (hr.trans inf_le_right)⟩

theorem linearSet_inter_card (U : Submodule F V) (W : Submodule K V)
    (hU : Scattered (K := K) U) :
    (linearSet U ∩ pointsIn W).card =
      pointNumber (Fintype.card F) (finrank F (U ⊓ W.restrictScalars F : Submodule F V)) := by
  rw [linearSet_inter,linearSet_card]
  intro p
  apply le_trans (Submodule.finrank_mono (inf_le_inf_right _ inf_le_left))
  exact hU p

omit [Fintype F] [Fintype K] [Finite V] [FiniteDimensional K V] in
theorem intersection_rank_ge_two (U : Submodule F V) (W : Submodule K V)
    (hu : finrank F U = 6) (hv : finrank F V = 12) (hw : finrank F (W.restrictScalars F) = 8) :
    2 ≤ finrank F (U ⊓ W.restrictScalars F : Submodule F V) := by
  have hs := Submodule.finrank_sup_add_finrank_inf_eq U (W.restrictScalars F)
  have hle := Submodule.finrank_le (U ⊔ W.restrictScalars F)
  omega


local instance : Finite (Module.Dual K V) :=
  Finite.of_injective (fun f : Module.Dual K V => (f : V → K)) DFunLike.coe_injective
local instance : Fintype (Projectivization K (Module.Dual K V)) := Fintype.ofFinite _
local instance : DecidableEq (Projectivization K (Module.Dual K V)) := Classical.decEq _

def planeLine (l : Projectivization K (Module.Dual K V)) : Finset (Projectivization K V) :=
  pointsIn l.submodule.dualCoannihilator

omit [Fintype K] [Finite V] in
theorem line_rank (hV : finrank K V = 3) (l : Projectivization K (Module.Dual K V)) :
    finrank K l.submodule.dualCoannihilator = 2 := by
  have hh := Subspace.finrank_add_finrank_dualCoannihilator_eq l.submodule
  rw [l.finrank_submodule,hV] at hh
  omega

theorem planeLine_mem (p : Projectivization K V) (l : Projectivization K (Module.Dual K V)) :
    p ∈ planeLine l ↔ l ∈ pointsIn p.submodule.dualAnnihilator := by
  simp only [planeLine,mem_pointsIn]
  exact Submodule.le_dualAnnihilator_iff_le_dualCoannihilator.symm

theorem plane_line_count (hV : finrank K V = 3) (p : Projectivization K V) :
    (∑ l : Projectivization K (Module.Dual K V), if p∈planeLine l then 1 else 0 : ℕ) =
      Fintype.card K + 1 := by
  classical
  have hE : (univ.filter (fun l => p∈planeLine l)) = pointsIn p.submodule.dualAnnihilator := by
    ext l
    simp [planeLine_mem]
  rw [sum_boole,hE,pointsIn_card]
  have hh := Subspace.finrank_add_finrank_dualAnnihilator_eq p.submodule
  rw [p.finrank_submodule,hV] at hh
  rw [show finrank K p.submodule.dualAnnihilator = 2 by omega]
  simp [pointNumber,sum_range_succ,add_comm]

theorem plane_unique_line (hV : finrank K V = 3) (p r : Projectivization K V) (hne : p ≠ r) :
    (∑ l : Projectivization K (Module.Dual K V), if p∈planeLine l ∧ r∈planeLine l then 1 else 0 : ℕ) =
      1 := by
  classical
  have hE : (univ.filter (fun l => p∈planeLine l ∧ r∈planeLine l)) =
      pointsIn (p.submodule ⊔ r.submodule).dualAnnihilator := by
    ext l
    simp only [mem_filter,mem_univ,true_and,planeLine_mem,mem_pointsIn,
      Submodule.dualAnnihilator_sup_eq,le_inf_iff]
  rw [sum_boole,hE,pointsIn_card]
  have hne' : p.submodule ≠ r.submodule := fun h => hne (Projectivization.submodule_injective h)
  have hsup : finrank K (p.submodule ⊔ r.submodule : Submodule K V) = 2 := by
    have hlt : p.submodule < p.submodule ⊔ r.submodule := by
      apply lt_of_le_of_ne le_sup_left
      intro he
      have hle : r.submodule ≤ p.submodule := he ▸ le_sup_right
      have heq : r.submodule = p.submodule := Submodule.eq_of_le_of_finrank_le hle (by
        rw [r.finrank_submodule,p.finrank_submodule])
      exact hne' heq.symm
    have hL := Submodule.finrank_lt_finrank_of_lt hlt
    have hU := Submodule.finrank_sup_add_finrank_inf_eq p.submodule r.submodule
    rw [p.finrank_submodule,r.finrank_submodule] at hU
    rw [p.finrank_submodule] at hL
    omega
  have hh := Subspace.finrank_add_finrank_dualAnnihilator_eq (p.submodule ⊔ r.submodule)
  rw [hsup,hV] at hh
  rw [show finrank K (p.submodule ⊔ r.submodule).dualAnnihilator = 1 by omega]
  simp [pointNumber]


theorem planeLine_pair_inter_card (hV : finrank K V = 3)
    (l k : Projectivization K (Module.Dual K V)) (hne : l ≠ k) :
    (planeLine l ∩ planeLine k).card = 1 := by
  classical
  let A := l.submodule.dualCoannihilator
  let B := k.submodule.dualCoannihilator
  have hA : finrank K A = 2 := line_rank hV l
  have hB : finrank K B = 2 := line_rank hV k
  have hne' : A ≠ B := by
    intro h
    have he := congrArg (fun W : Submodule K V => W.dualAnnihilator) h
    dsimp [A,B] at he
    rw [Subspace.dualCoannihilator_dualAnnihilator_eq,
      Subspace.dualCoannihilator_dualAnnihilator_eq] at he
    exact hne (Projectivization.submodule_injective he)
  have hlt : A < A⊔B := by
    apply lt_of_le_of_ne le_sup_left
    intro he
    have hle : B ≤ A := he ▸ le_sup_right
    exact hne' (Submodule.eq_of_le_of_finrank_le hle (by omega)).symm
  have hl := Submodule.finrank_lt_finrank_of_lt hlt
  have hu := Submodule.finrank_le (A⊔B)
  have hh := Submodule.finrank_sup_add_finrank_inf_eq A B
  have hd : finrank K (A⊓B : Submodule K V) = 1 := by omega
  have he : planeLine l ∩ planeLine k = pointsIn (A⊓B) := by
    ext p
    simp [planeLine,mem_pointsIn,A,B,le_inf_iff]
  rw [he,pointsIn_card,hd]
  simp [pointNumber]

theorem plane_order (hV : finrank K V = 3) :
    Fintype.card (Projectivization K (Module.Dual K V)) =
    (Fintype.card K)^2 + Fintype.card K + 1 := by
  rw [FiniteGeometry.HyperplaneNeighbourhoods.projective_card,
    Subspace.dual_finrank_eq,hV,FiniteGeometry.QGraphSpectral.pointNumber_three]

variable [FiniteDimensional F K]

theorem scattered_rank_six_two_intersections (U : Submodule F V)
    (hU : Scattered (K := K) U) (hu : finrank F U = 6)
    (hV : finrank K V = 3) (hK : finrank F K = 4) :
    ∀ l : Projectivization K (Module.Dual K V),
      count planeLine (linearSet U) l = Fintype.card F+1 ∨
      count planeLine (linearSet U) l = (Fintype.card F)^2+Fintype.card F+1 := by
  classical
  let q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hcard : Fintype.card K = q^4 := by
    rw [Module.card_eq_pow_finrank (K := F),hK]
  have hv : finrank F V = 12 := by
    rw [← Module.finrank_mul_finrank F K V,hK,hV]
  have hS : (linearSet (K := K) U).card = M q := by
    rw [linearSet_card U hU,hu]
    dsimp [M,A]
    simp only [pointNumber,sum_range_succ,sum_range_zero,pow_zero,zero_add]
    ring
  have hN : Fintype.card (Projectivization K (Module.Dual K V)) = N q := by
    rw [plane_order hV,hcard]
    unfold N
    ring
  have hgap : ∀ l : Projectivization K (Module.Dual K V),
      count planeLine (linearSet U) l = q+1 ∨
        q^2+q+1 ≤ count planeLine (linearSet U) l := by
    intro l
    let W := l.submodule.dualCoannihilator
    have hwK : finrank K W = 2 := line_rank hV l
    have hwF : finrank F (W.restrictScalars F) = 8 := by
      change finrank F W = 8
      rw [← Module.finrank_mul_finrank F K W,hK,hwK]
    have hd := intersection_rank_ge_two U W hu hv hwF
    change (linearSet U ∩ pointsIn W).card = q+1 ∨
      q^2+q+1 ≤ (linearSet U ∩ pointsIn W).card
    rw [linearSet_inter_card U W hU]
    by_cases h2 : finrank F (U ⊓ W.restrictScalars F : Submodule F V) = 2
    · left
      rw [h2,FiniteGeometry.QGraphSpectral.pointNumber_two]
    · right
      rw [← FiniteGeometry.QGraphSpectral.pointNumber_three]
      exact FiniteGeometry.QGraphSpectral.pointNumber_mono _ (by omega)
  exact two_intersections q hq planeLine (linearSet U) hN hS
    (fun p => by rw [plane_line_count hV p,hcard]) (plane_unique_line hV) hgap

theorem scattered_packing {I : Type*} [Fintype I] (U : I → Submodule F V)
    (hu : ∀ i, finrank F (U i) = 6) (hs : ∀ i, Scattered (K := K) (U i))
    (hV : finrank K V = 3) (hK : finrank F K = 4)
    (hd : ∀ i j, i ≠ j → Disjoint (linearSet (K := K) (U i)) (linearSet (K := K) (U j))) :
    Fintype.card I ≤ (Fintype.card F)^2*(Fintype.card F-1) := by
  classical
  let q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hcard : Fintype.card K = q^4 := by
    rw [Module.card_eq_pow_finrank (K := F),hK]
  have hN : Fintype.card (Projectivization K (Module.Dual K V)) = N q := by
    rw [plane_order hV,hcard]
    unfold N
    ring
  have hS : ∀ i, (linearSet (K := K) (U i)).card = M q := by
    intro i
    rw [linearSet_card _ (hs i),hu i]
    dsimp [M,A]
    simp only [pointNumber,sum_range_succ,sum_range_zero,pow_zero,zero_add]
    ring
  exact packing_bound q hq planeLine (fun i => linearSet (U i)) hN hS
    (fun p => by rw [plane_line_count hV p,hcard]) (plane_unique_line hV)
    (fun i => scattered_rank_six_two_intersections (U i) (hs i) (hu i) hV hK) hd


theorem scattered_complement {I : Type*} [Fintype I] (U : I → Submodule F V)
    (hu : ∀ i, finrank F (U i) = 6) (hs : ∀ i, Scattered (K := K) (U i))
    (hV : finrank K V = 3) (hK : finrank F K = 4)
    (hI : Fintype.card I = (Fintype.card F)^2*(Fintype.card F-1))
    (hd : ∀ i j, i ≠ j → Disjoint (linearSet (K := K) (U i)) (linearSet (K := K) (U j))) :
    let C : Finset (Projectivization K V) := (univ.biUnion (fun i => linearSet (U i)))ᶜ
    C.card = A (Fintype.card F) ∧ ∀ l : Projectivization K (Module.Dual K V),
      count planeLine C l = 1 ∨ count planeLine C l = (Fintype.card F)^2+1 := by
  classical
  let q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hcard : Fintype.card K = q^4 := by
    rw [Module.card_eq_pow_finrank (K := F),hK]
  have hN : Fintype.card (Projectivization K (Module.Dual K V)) = N q := by
    rw [plane_order hV,hcard]
    unfold N
    ring
  have hP : Fintype.card (Projectivization K V) = N q := by
    rw [FiniteGeometry.HyperplaneNeighbourhoods.projective_card,hV,
      FiniteGeometry.QGraphSpectral.pointNumber_three,hcard]
    unfold N
    ring
  have hS : ∀ i, (linearSet (K := K) (U i)).card = M q := by
    intro i
    rw [linearSet_card _ (hs i), hu i]
    dsimp [M,A]
    simp only [pointNumber,sum_range_succ,sum_range_zero,pow_zero,zero_add]
    ring
  have hline : ∀ l : Projectivization K (Module.Dual K V), (planeLine l).card = q^4+1 := by
    intro l
    rw [planeLine,pointsIn_card,line_rank hV,
      FiniteGeometry.QGraphSpectral.pointNumber_two,hcard]
  refine ⟨complement_size q hq (fun i => linearSet (U i)) hP hI hS hd, ?_⟩
  exact complement_two_intersections q hq planeLine (fun i => linearSet (U i)) hN hI hS hline
    (fun p => by rw [plane_line_count hV p,hcard]) (plane_unique_line hV)
    (fun i => scattered_rank_six_two_intersections (U i) (hs i) (hu i) hV hK) hd


theorem scattered_complement_secants {I : Type*} [Fintype I] (U : I → Submodule F V)
    (hu : ∀ i, finrank F (U i) = 6) (hs : ∀ i, Scattered (K := K) (U i))
    (hV : finrank K V = 3) (hK : finrank F K = 4)
    (hI : Fintype.card I = (Fintype.card F)^2*(Fintype.card F-1))
    (hd : ∀ i j, i ≠ j → Disjoint (linearSet (K := K) (U i)) (linearSet (K := K) (U j))) :
    let C : Finset (Projectivization K V) := (univ.biUnion (fun i => linearSet (U i)))ᶜ
    ∀ l k : Projectivization K (Module.Dual K V), l ≠ k →
      count planeLine C l = (Fintype.card F)^2+1 →
      count planeLine C k = (Fintype.card F)^2+1 →
      (planeLine l ∩ planeLine k).card = 1 ∧ planeLine l ∩ planeLine k ⊆ C := by
  classical
  let q := Fintype.card F
  have hcard : Fintype.card K = q^4 := by
    rw [Module.card_eq_pow_finrank (K := F),hK]
  let C : Finset (Projectivization K V) := (univ.biUnion (fun i => linearSet (U i)))ᶜ
  have h := scattered_complement U hu hs hV hK hI hd
  change C.card = A q ∧ _ at h
  obtain ⟨hC,ht⟩ := h
  have hC' : C.card = (q^2)^2+q^2+1 := by rw [hC]; unfold A; ring
  have hr : ∀ p : Projectivization K V,
      (∑ l : Projectivization K (Module.Dual K V), if p∈planeLine l then 1 else 0 : ℕ) =
        (q^2)^2+1 := by
    intro p
    rw [plane_line_count hV p,hcard]
    ring
  change ∀ l k : Projectivization K (Module.Dual K V), l ≠ k →
    count planeLine C l = q^2+1 → count planeLine C k = q^2+1 →
      (planeLine l ∩ planeLine k).card = 1 ∧ planeLine l ∩ planeLine k ⊆ C
  intro l k hlk hl hk
  refine ⟨planeLine_pair_inter_card hV l k hlk, ?_⟩
  exact secants_meet_inside (q^2) (by positivity) planeLine C hC' hr (plane_unique_line hV)
    ht l k hlk hl hk


theorem scattered_complement_quadrangle {I : Type*} [Fintype I] (U : I → Submodule F V)
    (hu : ∀ i, finrank F (U i) = 6) (hs : ∀ i, Scattered (K := K) (U i))
    (hV : finrank K V = 3) (hK : finrank F K = 4)
    (hI : Fintype.card I = (Fintype.card F)^2*(Fintype.card F-1))
    (hd : ∀ i j, i ≠ j → Disjoint (linearSet (K := K) (U i)) (linearSet (K := K) (U j))) :
    let C : Finset (Projectivization K V) := (univ.biUnion (fun i => linearSet (U i)))ᶜ
    ∃ a ∈ C, ∃ b ∈ C, ∃ c ∈ C, ∃ d ∈ C,
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ d ≠ a ∧ d ≠ b ∧ d ≠ c ∧
      (∀ l, ¬ (a∈planeLine l ∧ b∈planeLine l ∧ c∈planeLine l)) ∧
      (∀ l, ¬ (a∈planeLine l ∧ b∈planeLine l ∧ d∈planeLine l)) ∧
      (∀ l, ¬ (a∈planeLine l ∧ c∈planeLine l ∧ d∈planeLine l)) ∧
      (∀ l, ¬ (b∈planeLine l ∧ c∈planeLine l ∧ d∈planeLine l)) := by
  classical
  let q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  let C : Finset (Projectivization K V) := (univ.biUnion (fun i => linearSet (U i)))ᶜ
  have h := scattered_complement U hu hs hV hK hI hd
  change C.card = A q ∧ _ at h
  obtain ⟨hC,ht⟩ := h
  have hC' : C.card = (q^2)^2+q^2+1 := by rw [hC]; unfold A; ring
  have hh : 4 ≤ q^2 := by nlinarith
  exact subplane_quadrangle (q^2) hh planeLine C hC' (plane_unique_line hV) ht


theorem scattered_complement_unique_secant {I : Type*} [Fintype I] (U : I → Submodule F V)
    (hu : ∀ i, finrank F (U i) = 6) (hs : ∀ i, Scattered (K := K) (U i))
    (hV : finrank K V = 3) (hK : finrank F K = 4)
    (hI : Fintype.card I = (Fintype.card F)^2*(Fintype.card F-1))
    (hd : ∀ i j, i ≠ j → Disjoint (linearSet (K := K) (U i)) (linearSet (K := K) (U j))) :
    let C : Finset (Projectivization K V) := (univ.biUnion (fun i => linearSet (U i)))ᶜ
    ∀ p r : Projectivization K V, p ∈ C → r ∈ C → p ≠ r →
      ∃ l, p∈planeLine l ∧ r∈planeLine l ∧ count planeLine C l = (Fintype.card F)^2+1 ∧
        ∀ k, p∈planeLine k → r∈planeLine k → k=l := by
  classical
  let C : Finset (Projectivization K V) := (univ.biUnion (fun i => linearSet (U i)))ᶜ
  have h := scattered_complement U hu hs hV hK hI hd
  exact fun p r hp hr hn => unique_secant_of_count ((Fintype.card F)^2) planeLine C
    (plane_unique_line hV) h.2 p r hp hr hn

end Geometry

end FiniteGeometry.ScatteredMoments
