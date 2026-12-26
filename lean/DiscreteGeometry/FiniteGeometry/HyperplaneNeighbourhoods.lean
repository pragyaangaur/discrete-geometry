import FiniteGeometry.QGraphSpectral

namespace FiniteGeometry.HyperplaneNeighbourhoods
open Module Finset Projectivization
open scoped BigOperators Classical
open FiniteGeometry.QGraphSpectral (pointNumber)

theorem pointNumber_add (q a b : ℕ) :
    pointNumber q (a+b)=pointNumber q a+q^a*pointNumber q b := by
  unfold pointNumber
  rw [Finset.sum_range_add]
  simp_rw [pow_add]
  rw [← Finset.mul_sum]

theorem pointNumber_product (q n d : ℕ) (hd : 1≤d) (hdn : d≤n) :
    pointNumber q (n-1)*pointNumber q d =
      pointNumber q n*pointNumber q (d-1)+q^(d-1)*pointNumber q (n-d) := by
  have hn : n=d+(n-d) := by omega
  have hn' : n-1=(d-1)+(n-d) := by omega
  have hD : d=1+(d-1) := by omega
  have hd' : pointNumber q d=1+q*pointNumber q (d-1) := by
    conv_lhs => rw [hD,pointNumber_add]
    simp [pointNumber]
  have hpow : q^d=q*q^(d-1) := by
    conv_lhs => rw [hD,pow_add]
    simp
  conv_lhs => rw [hn',pointNumber_add]
  conv_rhs => rw [hn,pointNumber_add]
  -- The n in the second expression for n-d must retain its original value.
  simp only [hpow]
  rw [hd',show d+(n-d)-d=n-d by omega]
  ring

noncomputable section Geometry
variable {K M : Type*} [Field K] [Fintype K] [AddCommGroup M] [Module K M]
  [Finite M] [FiniteDimensional K M]

local instance : Fintype (Projectivization K M) := Fintype.ofFinite _
local instance : DecidableEq (Projectivization K M) := Classical.decEq _

noncomputable def pointsIn (W : Submodule K M) : Finset (Projectivization K M) := by
  classical
  exact univ.filter fun p => p.submodule≤W

theorem mem_pointsIn (W : Submodule K M) (p : Projectivization K M) :
    p∈pointsIn W ↔ p.submodule≤W := by simp [pointsIn]

theorem pointsIn_card (W : Submodule K M) :
    (pointsIn W).card=pointNumber (Fintype.card K) (finrank K W) := by
  classical
  letI : Fintype (Projectivization K W) := Fintype.ofFinite _
  let f : Projectivization K W → Projectivization K M :=
    Projectivization.map W.subtype W.subtype_injective
  have hf : Function.Injective f := Projectivization.map_injective _ _
  have he : pointsIn W = univ.image f := by
    ext p
    rw [mem_pointsIn,Finset.mem_image]
    constructor
    · intro hp
      rw [Projectivization.submodule_eq] at hp
      have hm : p.rep∈W := hp (Submodule.mem_span_singleton_self p.rep)
      let r : W := ⟨p.rep,hm⟩
      have hr : r≠0 := fun h => p.rep_ne_zero (congrArg Subtype.val h)
      refine ⟨Projectivization.mk K r hr,mem_univ _,?_⟩
      rw [show f _ = Projectivization.map W.subtype W.subtype_injective (Projectivization.mk K r hr) from rfl,
        Projectivization.map_mk]
      exact p.mk_rep
    · rintro ⟨r,_,rfl⟩
      rw [← r.mk_rep]
      change (Projectivization.map W.subtype W.subtype_injective _).submodule≤W
      rw [Projectivization.map_mk,Projectivization.submodule_mk,Submodule.span_singleton_le_iff_mem]
      exact r.rep.property
  rw [he,Finset.card_image_of_injective _ hf,card_univ,← Nat.card_eq_fintype_card]
  simpa [pointNumber,Nat.card_eq_fintype_card] using
    (Projectivization.card_of_finrank K W (rfl : finrank K W=finrank K W))

theorem projective_card :
    Fintype.card (Projectivization K M)=pointNumber (Fintype.card K) (finrank K M) := by
  rw [← Nat.card_eq_fintype_card,Projectivization.card_of_finrank K M (rfl : finrank K M=finrank K M)]
  simp [pointNumber,Nat.card_eq_fintype_card]

theorem hyperplane_intersection_rank (H A : Submodule K M)
    (hh : finrank K H+1=finrank K M) (h : ¬ A≤H) :
    finrank K (A⊓H : Submodule K M)+1=finrank K A := by
  have hlt : H < H⊔A := by
    apply lt_of_le_of_ne le_sup_left
    intro he
    exact h (he ▸ le_sup_right)
  have hdim := Submodule.finrank_lt_finrank_of_lt hlt
  have hle := Submodule.finrank_le (H⊔A)
  have he : finrank K (H⊔A : Submodule K M)=finrank K M := by omega
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq A H
  rw [sup_comm A H,he] at hsum
  omega

/-- A symmetric family of d-dimensional closed neighbourhoods of projective
points in an arbitrary finite-dimensional vector space. -/
def SymmetricNeighbourhoods (N : Projectivization K M → Submodule K M) (d : ℕ) : Prop :=
  ∀ p, p.submodule≤N p ∧ finrank K (N p)=d ∧
    ∀ r, r.submodule≤N p ↔ p.submodule≤N r

noncomputable def contained (N : Projectivization K M → Submodule K M)
    (H : Submodule K M) : Finset (Projectivization K M) := by
  classical
  exact univ.filter fun p => N p≤H

theorem intersection_count (N : Projectivization K M → Submodule K M)
    {d : ℕ} (hN : SymmetricNeighbourhoods N d) (H : Submodule K M)
    (hH : finrank K H+1=finrank K M) (hd : 1≤d)
    (p : Projectivization K M) :
    (pointsIn (N p⊓H : Submodule K M)).card =
      pointNumber (Fintype.card K) (d-1)+
        if N p≤H then (Fintype.card K)^(d-1) else 0 := by
  classical
  by_cases hp : N p≤H
  · rw [inf_of_le_left hp,pointsIn_card,(hN p).2.1,if_pos hp]
    conv_lhs => rw [show d=(d-1)+1 by omega,pointNumber_add]
    simp [pointNumber]
  · rw [pointsIn_card,if_neg hp,add_zero]
    have hh := hyperplane_intersection_rank H (N p) hH hp
    rw [(hN p).2.1] at hh
    have he : finrank K (N p⊓H : Submodule K M)=d-1 := by omega
    rw [he]

/-- Sum of the counts of intersections with a hyperplane, by symmetry. -/
theorem sum_intersection_count (N : Projectivization K M → Submodule K M)
    {d : ℕ} (hN : SymmetricNeighbourhoods N d) (H : Submodule K M) :
    (∑ p, (pointsIn (N p⊓H : Submodule K M)).card)=
      (pointsIn H).card*pointNumber (Fintype.card K) d := by
  classical
  have hh (p : Projectivization K M) :
      (pointsIn (N p⊓H : Submodule K M)).card =
        ∑ r ∈ pointsIn H, if r.submodule≤N p then 1 else 0 := by
    simp [pointsIn,le_inf_iff,Finset.filter_filter,and_comm]
  simp_rw [hh]
  rw [Finset.sum_comm]
  have hr (r : Projectivization K M) (hr : r∈pointsIn H) :
      (∑ p : Projectivization K M, if r.submodule≤N p then 1 else 0) =
      pointNumber (Fintype.card K) d := by
    simp_rw [← (hN r).2.2]
    have hc := pointsIn_card (N r)
    rw [(hN r).2.1] at hc
    simpa [pointsIn] using hc
  rw [Finset.sum_congr rfl hr]
  simp

/-- Proposition 18.2 in the exact projective point model: every hyperplane
contains exactly the projective point count of dimension n-d neighbourhoods,
counted by their centres. In the regularity notation d=k+1. -/
theorem hyperplane_neighbourhood_count
    (N : Projectivization K M → Submodule K M)
    {d : ℕ} (hN : SymmetricNeighbourhoods N d) (H : Submodule K M)
    (hH : finrank K H+1=finrank K M) (hd : 1≤d) (hdn : d≤finrank K M) :
    (contained N H).card=pointNumber (Fintype.card K) (finrank K M-d) := by
  classical
  let q := Fintype.card K
  let n := finrank K M
  have hHr : finrank K H=n-1 := by dsimp [n]; omega
  have hh := sum_intersection_count N hN H
  simp_rw [intersection_count N hN H hH hd] at hh
  rw [Finset.sum_add_distrib] at hh
  have hs : (∑ p : Projectivization K M, if N p≤H then q^(d-1) else 0)=
      (contained N H).card*q^(d-1) := by
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    rfl
  rw [show (Fintype.card K)=q from rfl,hs,Finset.sum_const,nsmul_eq_mul,card_univ,
    projective_card,pointsIn_card,hHr] at hh
  change pointNumber q n*pointNumber q (d-1)+(contained N H).card*q^(d-1)=
    pointNumber q (n-1)*pointNumber q d at hh
  rw [pointNumber_product q n d hd hdn] at hh
  have he := Nat.add_left_cancel hh
  rw [Nat.mul_comm (contained N H).card] at he
  exact Nat.eq_of_mul_eq_mul_left (by dsimp [q]; positivity) he

end Geometry
end FiniteGeometry.HyperplaneNeighbourhoods
