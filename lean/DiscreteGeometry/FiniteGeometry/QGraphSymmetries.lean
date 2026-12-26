import FiniteGeometry.RegularQGraphs
import Mathlib.LinearAlgebra.Projectivization.Basic

namespace FiniteGeometry.QGraphSymmetries

open Finset Module
open scoped BigOperators

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

abbrev P := Fin 7 → ZMod 2

def dot (a x : P) : ZMod 2 := ∑ i, a i*x i

/-- The actual rank-five neighbourhoods are precisely simultaneous kernels
of two distinct nonzero binary linear forms. This direction is the
completeness of the SAT reduction. -/
theorem rank_five_two_forms (N : Submodule (ZMod 2) P)
    (hN : finrank (ZMod 2) N=5) :
    ∃ a b : P, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧
      ∀ x : P, x ∈ N ↔ dot a x=0 ∧ dot b x=0 := by
  classical
  have hQ := N.finrank_quotient_add_finrank
  rw [hN] at hQ
  have hQ' : finrank (ZMod 2) (P ⧸ N)=2 := by
    simp [P] at hQ
    omega
  let e : (P ⧸ N) ≃ₗ[ZMod 2] (Fin 2 → ZMod 2) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [hQ']; simp)
  let F : P →ₗ[ZMod 2] (Fin 2 → ZMod 2) := e.toLinearMap.comp N.mkQ
  have hsurj : Function.Surjective F := e.surjective.comp N.mkQ_surjective
  let A (j : Fin 2) : P := fun i => F (Pi.single i 1) j
  have hmap (x : P) (j : Fin 2) : F x j = dot (A j) x := by
    have hx : (∑ i : Fin 7, x i • Pi.single i (1 : ZMod 2)) = x := by
      funext k
      simp [Pi.single_apply,mul_ite,eq_comm]
    calc
      _ = F (∑ i : Fin 7, x i • Pi.single i (1 : ZMod 2)) j := by rw [hx]
      _ = _ := by
        simp [A,dot,Finset.sum_apply,mul_comm]
  obtain ⟨u,hu⟩ := hsurj ![1,0]
  obtain ⟨v,hv⟩ := hsurj ![0,1]
  have hA : A 0 ≠ 0 := by
    intro h
    have hh := hmap u 0
    rw [hu,h] at hh
    simp [dot] at hh
  have hB : A 1 ≠ 0 := by
    intro h
    have hh := hmap v 1
    rw [hv,h] at hh
    simp [dot] at hh
  have hAB : A 0 ≠ A 1 := by
    intro h
    have h0 := hmap u 0
    have h1 := hmap u 1
    rw [h,← h1,hu] at h0
    simp at h0
  refine ⟨A 0,A 1,hA,hB,hAB,?_⟩
  intro x
  rw [← hmap,← hmap]
  have hF0 : F x=0 ↔ x ∈ N := by
    simp [F,LinearMap.comp_apply,Submodule.Quotient.mk_eq_zero]
  rw [← hF0]
  constructor
  · intro h
    simp [h]
  · rintro ⟨h0,h1⟩
    funext j
    fin_cases j
    · exact h0
    · exact h1

/-- Assign a rank-five closed neighbourhood to every nonzero point. -/
def RegularFour (N : P → Submodule (ZMod 2) P) : Prop :=
  ∀ x : P, x ≠ 0 → x ∈ N x ∧ finrank (ZMod 2) (N x)=5 ∧
    ∀ y : P, y ≠ 0 → (y ∈ N x ↔ x ∈ N y)

/-- Every binary rank-five q-graph has a two-form representation satisfying
self membership and symmetry. This is independent of any chosen symmetry. -/
theorem regular_four_two_form_family (N : P → Submodule (ZMod 2) P)
    (h : RegularFour N) :
    ∃ a b : P → P, ∀ x : P, x ≠ 0 →
      a x ≠ 0 ∧ b x ≠ 0 ∧ a x ≠ b x ∧
      (∀ y : P, y ∈ N x ↔ dot (a x) y=0 ∧ dot (b x) y=0) ∧
      dot (a x) x=0 ∧ dot (b x) x=0 ∧
      ∀ y : P, y ≠ 0 →
        (dot (a x) y=0 ∧ dot (b x) y=0 ↔ dot (a y) x=0 ∧ dot (b y) x=0) := by
  classical
  have hex (x : P) : ∃ a b : P, x ≠ 0 → a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧
      ∀ y : P, y ∈ N x ↔ dot a y=0 ∧ dot b y=0 := by
    by_cases hx : x=0
    · exact ⟨0,0,fun hn => (hn hx).elim⟩
    · obtain ⟨a,b,ha,hb,hab,he⟩ := rank_five_two_forms (N x) (h x hx).2.1
      exact ⟨a,b,fun _ => ⟨ha,hb,hab,he⟩⟩
  choose a b hab using hex
  refine ⟨a,b,?_⟩
  intro x hx
  obtain ⟨ha,hb,hne,he⟩ := hab x hx
  refine ⟨ha,hb,hne,he,(he x).mp (h x hx).1 |>.1,
    (he x).mp (h x hx).1 |>.2,?_⟩
  intro y hy
  rw [← he y,← (hab y hy).2.2.2 x]
  exact (h x hx).2.2 y hy

/-- Equivariance transports the membership test from a representative.
The antecedent is an arbitrary finite-order linear action; no particular
orbit enumeration or solver assumption is used. -/
theorem transport_membership (N : P → Submodule (ZMod 2) P)
    (g : P ≃ₗ[ZMod 2] P)
    (hinv : ∀ x y : P, y ∈ N x ↔ g y ∈ N (g x))
    (a b : P) (r : P)
    (h : ∀ y : P, y ∈ N r ↔ dot a y=0 ∧ dot b y=0)
    (y : P) : y ∈ N (g r) ↔ dot a (g.symm y)=0 ∧ dot b (g.symm y)=0 := by
  simpa using (hinv r (g.symm y)).symm.trans (h (g.symm y))


/-- In a binary vector space, any two nonzero vectors are related by a
linear automorphism, obtained by extending the isomorphism of their lines. -/
theorem move_nonzero {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    [Module.Finite (ZMod 2) M] (x y : M) (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ g : M ≃ₗ[ZMod 2] M, g x=y := by
  classical
  let X : Submodule (ZMod 2) M := (ZMod 2) ∙ x
  let Y : Submodule (ZMod 2) M := (ZMod 2) ∙ y
  let e : X ≃ₗ[ZMod 2] Y := LinearEquiv.ofFinrankEq _ _
    (by rw [show finrank (ZMod 2) X=1 from finrank_span_singleton hx,
      show finrank (ZMod 2) Y=1 from finrank_span_singleton hy])
  let xx : X := ⟨x,Submodule.mem_span_singleton_self x⟩
  have hne : (e xx).val ≠ 0 := by
    intro h
    have he : e xx=0 := Subtype.ext h
    have hxx : xx=0 := e.injective (by simpa using he)
    exact hx (congrArg Subtype.val hxx)
  obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp (e xx).property
  have ht0 : t ≠ 0 := by
    intro hh; apply hne; simpa [hh] using ht.symm
  have ht1 : t=1 := (show ∀ u : ZMod 2, u≠0 → u=1 by decide) t ht0
  obtain ⟨g,hg⟩ := Submodule.exists_linearEquiv_restrict_eq e
  refine ⟨g,?_⟩
  have hh := hg xx
  change (e xx).val=g x at hh
  rw [← hh,← ht,ht1,one_smul]

def firstPoint : P := Pi.single 0 1

def tailMap : P →ₗ[ZMod 2] (Fin 2 → ZMod 2) where
  toFun x := ![x 5,x 6]
  map_add' x y := by ext j; fin_cases j <;> rfl
  map_smul' a x := by ext j; fin_cases j <;> rfl

def standard : Submodule (ZMod 2) P := tailMap.ker

theorem first_ne_zero : firstPoint ≠ 0 := by decide

theorem first_mem_standard : firstPoint ∈ standard := by
  change tailMap firstPoint=0
  decide

theorem standard_rank : finrank (ZMod 2) standard=5 := by
  have hsurj : Function.Surjective tailMap := by
    intro y
    refine ⟨![0,0,0,0,0,y 0,y 1],?_⟩
    funext j; fin_cases j <;> rfl
  have hh := tailMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj,finrank_top] at hh
  have h2 : finrank (ZMod 2) (Fin 2 → ZMod 2)=2 := by simp
  have h7 : finrank (ZMod 2) P=7 := by simp [P]
  rw [h2,h7] at hh
  change finrank (ZMod 2) tailMap.ker=5
  omega

theorem standard_mem (x : P) : x ∈ standard ↔ x 5=0 ∧ x 6=0 := by
  change tailMap x=0 ↔ _
  constructor
  · intro h
    exact ⟨congrFun h 0,congrFun h 1⟩
  · rintro ⟨h5,h6⟩
    funext j
    fin_cases j
    · exact h5
    · exact h6

/-- The flag consisting of point 1 and its five-dimensional neighbourhood
can always be mapped to the fixed coordinate flag, keeping point 1 fixed. -/
theorem normalize_flag (S : Submodule (ZMod 2) P)
    (hs : finrank (ZMod 2) S=5) (hx : firstPoint ∈ S) :
    ∃ g : P ≃ₗ[ZMod 2] P, g firstPoint=firstPoint ∧ S.map g.toLinearMap=standard := by
  classical
  let e : S ≃ₗ[ZMod 2] standard := LinearEquiv.ofFinrankEq _ _ (hs.trans standard_rank.symm)
  let x : S := ⟨firstPoint,hx⟩
  let y : standard := ⟨firstPoint,first_mem_standard⟩
  have hx0 : x≠0 := by
    intro h; exact first_ne_zero (congrArg Subtype.val h)
  have hy0 : y≠0 := by
    intro h; exact first_ne_zero (congrArg Subtype.val h)
  obtain ⟨t,ht⟩ := move_nonzero (e x) y (by
    intro h; apply hx0; exact e.injective (by simpa using h)) hy0
  let f := e.trans t
  obtain ⟨g,hg⟩ := Submodule.exists_linearEquiv_restrict_eq f
  refine ⟨g,?_,?_⟩
  · have hh := hg x
    change (t (e x)).val=g firstPoint at hh
    rw [ht] at hh
    exact hh.symm
  · ext z
    constructor
    · rintro ⟨w,hw,hwz⟩
      have hh := hg ⟨w,hw⟩
      change (f ⟨w,hw⟩).val = g w at hh
      rw [← hwz,LinearEquiv.coe_coe,← hh]
      exact (f ⟨w,hw⟩).property
    · intro hz
      let w := f.symm ⟨z,hz⟩
      refine ⟨w.val,w.property,?_⟩
      have hh := hg w
      change (f w).val = g w.val at hh
      change g w.val=z
      rw [← hh]
      simp [w]

/-- A q-graph can be transported by the flag-normalizing automorphism. -/
theorem exists_normalized_regular_four (N : P → Submodule (ZMod 2) P)
    (h : RegularFour N) :
    ∃ N' : P → Submodule (ZMod 2) P, RegularFour N' ∧ N' firstPoint=standard := by
  classical
  obtain ⟨g,hg,hs⟩ := normalize_flag (N firstPoint) (h firstPoint first_ne_zero).2.1
    (h firstPoint first_ne_zero).1
  let N' : P → Submodule (ZMod 2) P := fun x => (N (g.symm x)).map g.toLinearMap
  refine ⟨N',?_,?_⟩
  · intro x hx
    have hne : g.symm x≠0 := by
      intro he; apply hx; simpa using congrArg g he
    refine ⟨?_,?_,?_⟩
    · rw [Submodule.mem_map_equiv]
      exact (h _ hne).1
    · exact (LinearEquiv.finrank_map_eq _ _).trans (h _ hne).2.1
    · intro y hy
      have hye : g.symm y≠0 := by
        intro he; apply hy; simpa using congrArg g he
      simpa only [N',Submodule.mem_map_equiv] using (h _ hne).2.2 _ hye
  · have hh : g.symm firstPoint=firstPoint := g.symm_apply_eq.mpr hg.symm
    simpa [N',hh] using hs


/-- Unsigned integer encoding of a binary vector, low coordinate first. -/
def code (x : P) : ℕ :=
  (x 0).val+2*(x 1).val+4*(x 2).val+8*(x 3).val+16*(x 4).val+
    32*(x 5).val+64*(x 6).val

theorem code_injective : Function.Injective code := by
  intro x y h
  have hx0 := (x 0).val_lt
  have hx1 := (x 1).val_lt
  have hx2 := (x 2).val_lt
  have hx3 := (x 3).val_lt
  have hx4 := (x 4).val_lt
  have hx5 := (x 5).val_lt
  have hx6 := (x 6).val_lt
  have hy0 := (y 0).val_lt
  have hy1 := (y 1).val_lt
  have hy2 := (y 2).val_lt
  have hy3 := (y 3).val_lt
  have hy4 := (y 4).val_lt
  have hy5 := (y 5).val_lt
  have hy6 := (y 6).val_lt
  unfold code at h
  funext i
  fin_cases i
  · change x 0=y 0; apply ZMod.val_injective; omega
  · change x 1=y 1; apply ZMod.val_injective; omega
  · change x 2=y 2; apply ZMod.val_injective; omega
  · change x 3=y 3; apply ZMod.val_injective; omega
  · change x 4=y 4; apply ZMod.val_injective; omega
  · change x 5=y 5; apply ZMod.val_injective; omega
  · change x 6=y 6; apply ZMod.val_injective; omega

theorem binary_add_self (x : P) : x+x=0 := by
  funext i
  exact (show ∀ t : ZMod 2, t+t=0 by decide) (x i)

theorem dot_add_left (a b x : P) : dot (a+b) x=dot a x+dot b x := by
  simp [dot,add_mul,Finset.sum_add_distrib]

/-- Any rank-five subspace has a unique type of ordered basis of its
two-dimensional annihilator: the two smallest nonzero forms. Existence
is sufficient to justify the canonical-order SAT restriction. -/
theorem rank_five_ordered_forms (N : Submodule (ZMod 2) P)
    (hN : finrank (ZMod 2) N=5) :
    ∃ a b : P, a≠0 ∧ b≠0 ∧ a≠b ∧ code a<code b ∧ code b<code (a+b) ∧
      ∀ x : P, x∈N ↔ dot a x=0 ∧ dot b x=0 := by
  obtain ⟨a,b,ha,hb,hab,h⟩ := rank_five_two_forms N hN
  let c := a+b
  have hac : a+c=b := by dsimp [c]; rw [← add_assoc,binary_add_self,zero_add]
  have hbc : b+c=a := by dsimp [c]; rw [add_comm a b,← add_assoc,binary_add_self,zero_add]
  have hca : c+a=b := by rw [add_comm,hac]
  have hcb : c+b=a := by rw [add_comm,hbc]
  have hc : c≠0 := by
    intro he
    rw [he,add_zero] at hac
    exact hab hac
  have hneac : a≠c := by intro he; rw [← he,binary_add_self] at hac; exact hb hac.symm
  have hnebc : b≠c := by intro he; rw [← he,binary_add_self] at hbc; exact ha hbc.symm
  have hAB : code a≠code b := fun he => hab (code_injective he)
  have hAC : code a≠code c := fun he => hneac (code_injective he)
  have hBC : code b≠code c := fun he => hnebc (code_injective he)
  have h_ac (x : P) : x∈N ↔ dot a x=0 ∧ dot c x=0 := by
    rw [h,show c=a+b from rfl,dot_add_left]
    constructor
    · rintro ⟨h1,h2⟩; simp [h1,h2]
    · rintro ⟨h1,h2⟩; simp_all
  have h_bc (x : P) : x∈N ↔ dot b x=0 ∧ dot c x=0 := by
    rw [h,show c=a+b from rfl,dot_add_left]
    constructor
    · rintro ⟨h1,h2⟩; simp [h1,h2]
    · rintro ⟨h1,h2⟩; simp_all
  have hcases : (code a<code b ∧ code b<code c) ∨
      (code a<code c ∧ code c<code b) ∨
      (code b<code a ∧ code a<code c) ∨
      (code b<code c ∧ code c<code a) ∨
      (code c<code a ∧ code a<code b) ∨
      (code c<code b ∧ code b<code a) := by omega
  rcases hcases with h1|h1|h1|h1|h1|h1
  · exact ⟨a,b,ha,hb,hab,h1.1,h1.2,h⟩
  · exact ⟨a,c,ha,hc,hneac,h1.1,hac.symm ▸ h1.2,h_ac⟩
  · exact ⟨b,a,hb,ha,Ne.symm hab,h1.1,by simpa [add_comm,c] using h1.2,fun x => by rw [h,and_comm]⟩
  · exact ⟨b,c,hb,hc,hnebc,h1.1,hbc.symm ▸ h1.2,h_bc⟩
  · exact ⟨c,a,hc,ha,Ne.symm hneac,h1.1,hca.symm ▸ h1.2,fun x => by rw [h_ac,and_comm]⟩
  · exact ⟨c,b,hc,hb,Ne.symm hnebc,h1.1,hcb.symm ▸ h1.2,fun x => by rw [h_bc,and_comm]⟩

def fixedA : P := Pi.single 5 1
def fixedB : P := Pi.single 6 1

theorem fixed_forms (x : P) :
    x∈standard ↔ dot fixedA x=0 ∧ dot fixedB x=0 := by
  rw [standard_mem]
  simp [dot,fixedA,fixedB,Pi.single_apply,ite_mul]

/-- The complete mathematical normalization used in the unrestricted CNF:
a fixed rank-five flag at vector 1 and ordered pairs of independent
annihilating forms at every nonzero point. -/
theorem normalized_ordered_family (N : P → Submodule (ZMod 2) P) (h : RegularFour N) :
    ∃ a b : P → P, a firstPoint=fixedA ∧ b firstPoint=fixedB ∧
      ∀ x : P, x≠0 →
        a x≠0 ∧ b x≠0 ∧ a x≠b x ∧
        code (a x)<code (b x) ∧ code (b x)<code (a x+b x) ∧
        dot (a x) x=0 ∧ dot (b x) x=0 ∧
        ∀ y : P, y≠0 →
          (dot (a x) y=0 ∧ dot (b x) y=0 ↔
           dot (a y) x=0 ∧ dot (b y) x=0) := by
  classical
  obtain ⟨N',hN',hfixed⟩ := exists_normalized_regular_four N h
  have hex (x : P) : ∃ a b : P, (x=firstPoint → a=fixedA ∧ b=fixedB) ∧
      (x≠0 → a≠0 ∧ b≠0 ∧ a≠b ∧ code a<code b ∧ code b<code (a+b) ∧
        ∀ y, y∈N' x ↔ dot a y=0 ∧ dot b y=0) := by
    by_cases hx : x=firstPoint
    · subst x
      refine ⟨fixedA,fixedB,fun _ => ⟨rfl,rfl⟩,fun _ => ⟨by decide,by decide,by decide,by decide,by decide,?_⟩⟩
      intro y
      rw [hfixed,fixed_forms]
    · by_cases hzero : x=0
      · exact ⟨0,0,fun hh => (hx hh).elim,fun hh => (hh hzero).elim⟩
      · obtain ⟨a,b,ha,hb,hab,hcode,hcode',he⟩ := rank_five_ordered_forms (N' x) (hN' x hzero).2.1
        exact ⟨a,b,fun hh => (hx hh).elim,fun _ => ⟨ha,hb,hab,hcode,hcode',he⟩⟩
  choose a b hab using hex
  refine ⟨a,b,((hab firstPoint).1 rfl).1,((hab firstPoint).1 rfl).2,?_⟩
  intro x hx
  obtain ⟨ha,hb,hne,hcode,hcode',he⟩ := (hab x).2 hx
  have hxx := he x |>.mp (hN' x hx).1
  refine ⟨ha,hb,hne,hcode,hcode',hxx.1,hxx.2,?_⟩
  intro y hy
  rw [← he y,← ((hab y).2 hy).2.2.2.2.2 x]
  exact (hN' x hx).2.2 y hy

end FiniteGeometry.QGraphSymmetries
