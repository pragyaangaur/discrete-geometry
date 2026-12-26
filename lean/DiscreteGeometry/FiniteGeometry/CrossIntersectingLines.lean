import FiniteGeometry.QGraphSpectral

open Finset
namespace FiniteGeometry.CrossIntersectingLines

variable {α : Type*} [Fintype α] [DecidableEq α]

def LinearTriples (L : Finset (Finset α)) : Prop :=
  (∀ l ∈ L, l.card = 3) ∧
  (∀ l ∈ L, ∀ m ∈ L, l ≠ m → (l ∩ m).card ≤ 1)

def Meets (a b : Finset α) : Prop := (a ∩ b).Nonempty

omit [Fintype α] in
theorem meets_symm {a b : Finset α} (h : Meets a b) : Meets b a := by
  simpa [Meets, inter_comm] using h

def pencil (L : Finset (Finset α)) (p : α) := L.filter (p ∈ ·)

def pairPencil (L : Finset (Finset α)) (p q : α) :=
  L.filter (fun l => p ∈ l ∧ q ∈ l)

omit [Fintype α] in
theorem pairPencil_card {L : Finset (Finset α)} (hL : LinearTriples L)
    {p q : α} (hpq : p ≠ q) : (pairPencil L p q).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  simp only [pairPencil, mem_filter] at ha hb
  by_contra hab
  have hs : {p,q} ⊆ a ∩ b := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact mem_inter.mpr ⟨ha.2.1,hb.2.1⟩
    · exact mem_inter.mpr ⟨ha.2.2,hb.2.2⟩
  have hc := card_le_card hs
  simp [hpq] at hc
  have := hL.2 a ha.1 b hb.1 hab
  omega

theorem pencil_card {L : Finset (Finset α)} (hL : LinearTriples L)
    (hα : Fintype.card α = 31) (p : α) : (pencil L p).card ≤ 15 := by
  classical
  have hd : (↑(pencil L p) : Set (Finset α)).PairwiseDisjoint
      (fun l => l.erase p) := by
    intro a ha b hb hab
    change a ∈ pencil L p at ha
    change b ∈ pencil L p at hb
    simp only [pencil, mem_filter] at ha hb
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have hx' := mem_erase.mp hx
    have hy' := mem_erase.mp hy
    have hs : {p,x} ⊆ a ∩ b := by
      intro y hy
      simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact mem_inter.mpr ⟨ha.2,hb.2⟩
      · exact mem_inter.mpr ⟨hx'.2,hy'.2⟩
    have hc := card_le_card hs
    simp [Ne.symm hx'.1] at hc
    have := hL.2 a ha.1 b hb.1 hab
    omega
  have hs : (pencil L p).biUnion (fun l => l.erase p) ⊆ univ.erase p := by
    intro x hx
    obtain ⟨l,_,hx⟩ := mem_biUnion.mp hx
    exact mem_erase.mpr ⟨(mem_erase.mp hx).1,mem_univ _⟩
  have hc := card_le_card hs
  rw [Finset.card_biUnion hd, card_erase_of_mem (mem_univ _), card_univ, hα] at hc
  have he : ∀ l ∈ pencil L p, (l.erase p).card = 2 := by
    intro l hl
    simp only [pencil,mem_filter] at hl
    rw [card_erase_of_mem hl.2,hL.1 l hl.1]
  rw [sum_congr rfl he] at hc
  simp at hc
  omega

omit [Fintype α] in
theorem join_bound {L F : Finset (Finset α)} (hL : LinearTriples L)
    (a b : Finset α) (hd : Disjoint a b)
    (hF : F ⊆ L) (hm : ∀ l ∈ F, Meets l a ∧ Meets l b) :
    F.card ≤ a.card * b.card := by
  classical
  have hs : F ⊆ (a.product b).biUnion (fun z => pairPencil L z.1 z.2) := by
    intro l hl
    obtain ⟨p,hp⟩ := (hm l hl).1
    obtain ⟨q,hq⟩ := (hm l hl).2
    have hp' := mem_inter.mp hp
    have hq' := mem_inter.mp hq
    exact mem_biUnion.mpr ⟨(p,q),mem_product.mpr ⟨hp'.2,hq'.2⟩,
      mem_filter.mpr ⟨hF hl,hp'.1,hq'.1⟩⟩
  calc
    F.card ≤ _ := card_le_card hs
    _ ≤ ∑ z ∈ a.product b, (pairPencil L z.1 z.2).card := card_biUnion_le
    _ ≤ ∑ _z ∈ a.product b, 1 := by
      apply sum_le_sum
      intro z hz
      have hz' := mem_product.mp hz
      apply pairPencil_card hL
      intro he
      exact (Finset.disjoint_left.mp hd) hz'.1 (he ▸ hz'.2)
    _ = a.card * b.card := by simp

theorem meet_one_bound {L F : Finset (Finset α)} (hL : LinearTriples L)
    (hα : Fintype.card α = 31) {a : Finset α} (ha : a ∈ L)
    (hF : F ⊆ L) (hm : ∀ l ∈ F, Meets l a) : F.card ≤ 43 := by
  classical
  have hs : F ⊆ {a} ∪ a.biUnion (fun p => (pencil L p).erase a) := by
    intro l hl
    by_cases he : l = a
    · exact mem_union_left _ (mem_singleton.mpr he)
    · obtain ⟨p,hp⟩ := hm l hl
      have hp' := mem_inter.mp hp
      exact mem_union_right _ (mem_biUnion.mpr ⟨p,hp'.2,
        mem_erase.mpr ⟨he,mem_filter.mpr ⟨hF hl,hp'.1⟩⟩⟩)
  have hc : (a.biUnion (fun p => (pencil L p).erase a)).card ≤ 42 := by
    calc
      _ ≤ ∑ p ∈ a, ((pencil L p).erase a).card := card_biUnion_le
      _ ≤ ∑ _p ∈ a, 14 := by
        apply sum_le_sum
        intro p hp
        have hp' : a ∈ pencil L p := mem_filter.mpr ⟨ha,hp⟩
        rw [card_erase_of_mem hp']
        have := pencil_card hL hα p
        omega
      _ = 42 := by simp [hL.1 a ha]
  have hu := card_union_le ({a} : Finset (Finset α)) (a.biUnion (fun p => (pencil L p).erase a))
  have hf := card_le_card hs
  simp only [card_singleton] at hu
  omega

omit [Fintype α] in
theorem off_pencil_bound {L F : Finset (Finset α)} (hL : LinearTriples L)
    {a b : Finset α} (ha : a ∈ L) (hb : b ∈ L) (hab : a ≠ b)
    {p : α} (hp : p ∈ a ∩ b) (hF : F ⊆ L)
    (hm : ∀ l ∈ F, Meets l a ∧ Meets l b) :
    (F.filter (fun l => p ∉ l)).card ≤ 4 := by
  classical
  have hd : Disjoint (a.erase p) (b.erase p) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have hs : {p,x} ⊆ a ∩ b := by
      intro y hy'
      simp only [mem_insert,mem_singleton] at hy'
      rcases hy' with rfl | rfl
      · exact hp
      · exact mem_inter.mpr ⟨(mem_erase.mp hx).2,(mem_erase.mp hy).2⟩
    have hc := card_le_card hs
    simp [Ne.symm (mem_erase.mp hx).1] at hc
    have := hL.2 a ha b hb hab
    omega
  have hs := join_bound hL (a.erase p) (b.erase p) hd
    (F := F.filter (fun l => p ∉ l)) (fun l hl => hF (mem_filter.mp hl).1) (by
      intro l hl
      obtain ⟨hla,hno⟩ := mem_filter.mp hl
      obtain ⟨x,hx⟩ := (hm l hla).1
      obtain ⟨y,hy⟩ := (hm l hla).2
      have hx' := mem_inter.mp hx
      have hy' := mem_inter.mp hy
      exact ⟨⟨x,mem_inter.mpr ⟨hx'.1,mem_erase.mpr ⟨fun he => hno (he ▸ hx'.1),hx'.2⟩⟩⟩,
        ⟨y,mem_inter.mpr ⟨hy'.1,mem_erase.mpr ⟨fun he => hno (he ▸ hy'.1),hy'.2⟩⟩⟩⟩)
  rwa [card_erase_of_mem (mem_inter.mp hp).1,card_erase_of_mem (mem_inter.mp hp).2,
    hL.1 a ha,hL.1 b hb] at hs

theorem meet_two_bound {L F : Finset (Finset α)} (hL : LinearTriples L)
    (hα : Fintype.card α = 31) {a b : Finset α} (ha : a ∈ L) (hb : b ∈ L)
    (hab : a ≠ b) (hF : F ⊆ L) (hm : ∀ l ∈ F, Meets l a ∧ Meets l b) :
    F.card ≤ 19 := by
  classical
  by_cases hd : Disjoint a b
  · have h := join_bound hL a b hd hF hm
    rw [hL.1 a ha,hL.1 b hb] at h
    omega
  · obtain ⟨p,hp⟩ := Finset.not_disjoint_iff_nonempty_inter.mp hd
    have ho := off_pencil_bound hL ha hb hab hp hF hm
    have hs : F.filter (p ∈ ·) ⊆ pencil L p := by
      intro l hl
      exact mem_filter.mpr ⟨hF (mem_filter.mp hl).1,(mem_filter.mp hl).2⟩
    have hc := card_le_card hs
    have hpencil := pencil_card hL hα p
    have ht := Finset.card_filter_add_card_filter_not (s := F) (p ∈ ·)
    omega

def Cross (F G : Finset (Finset α)) : Prop :=
  ∀ a ∈ F, ∀ b ∈ G, Meets a b

omit [Fintype α] in
theorem cross_symm {F G : Finset (Finset α)} (h : Cross F G) : Cross G F :=
  fun b hb a ha => meets_symm (h a ha b hb)

theorem intersecting_bound {L F : Finset (Finset α)} (hL : LinearTriples L)
    (hα : Fintype.card α = 31) (hF : F ⊆ L) (hi : Cross F F) :
    F.card ≤ 15 := by
  classical
  by_cases hsmall : F.card ≤ 1
  · omega
  obtain ⟨a,b,ha,hb,hab⟩ := Finset.one_lt_card_iff.mp (by omega : 1 < F.card)
  obtain ⟨p,hp⟩ := hi a ha b hb
  by_cases hc : ∀ l ∈ F, p ∈ l
  · exact (card_le_card (show F ⊆ pencil L p from fun l hl =>
      mem_filter.mpr ⟨hF hl,hc l hl⟩)).trans (pencil_card hL hα p)
  · push Not at hc
    obtain ⟨c,hc,hpc⟩ := hc
    have ho := off_pencil_bound hL (hF ha) (hF hb) hab hp hF
      (fun l hl => ⟨hi l hl a ha,hi l hl b hb⟩)
    have hs : F.filter (p ∈ ·) ⊆ c.biUnion (pairPencil L p) := by
      intro l hl
      obtain ⟨hlF,hlp⟩ := mem_filter.mp hl
      obtain ⟨x,hx⟩ := hi l hlF c hc
      have hx' := mem_inter.mp hx
      exact mem_biUnion.mpr ⟨x,hx'.2,mem_filter.mpr ⟨hF hlF,hlp,hx'.1⟩⟩
    have hthree : (F.filter (p ∈ ·)).card ≤ 3 := by
      calc
        _ ≤ _ := card_le_card hs
        _ ≤ ∑ x ∈ c, (pairPencil L p x).card := card_biUnion_le
        _ ≤ ∑ _x ∈ c, 1 := by
          apply sum_le_sum
          intro x hx
          apply pairPencil_card hL
          intro he
          exact hpc (he ▸ hx)
        _ = 3 := by simp [hL.1 c (hF hc)]
    have ht := Finset.card_filter_add_card_filter_not (s := F) (p ∈ ·)
    omega

theorem disjoint_family_bound {L F G H : Finset (Finset α)}
    (hL : LinearTriples L) (hα : Fintype.card α = 31)
    (hF : F ⊆ L) (hG : G ⊆ L) (hH : H ⊆ L)
    (hFG : Cross F G) (hFH : Cross F H) (hne : (G ∪ H).Nonempty)
    {a b : Finset α} (ha : a ∈ F) (hb : b ∈ F) (hd : Disjoint a b) :
    F.card + G.card + H.card ≤ 45 := by
  classical
  have hG9 := join_bound hL a b hd hG (fun l hl =>
    ⟨meets_symm (hFG a ha l hl), meets_symm (hFG b hb l hl)⟩)
  have hH9 := join_bound hL a b hd hH (fun l hl =>
    ⟨meets_symm (hFH a ha l hl), meets_symm (hFH b hb l hl)⟩)
  rw [hL.1 a (hF ha),hL.1 b (hF hb)] at hG9 hH9
  have hu : G ∪ H ⊆ L := union_subset hG hH
  have hcross : Cross F (G ∪ H) := by
    intro l hl m hm
    rcases mem_union.mp hm with hm | hm
    · exact hFG l hl m hm
    · exact hFH l hl m hm
  by_cases hsmall : (G ∪ H).card ≤ 1
  · obtain ⟨c,hc⟩ := hne
    have hone := meet_one_bound hL hα (hu hc) hF (fun l hl => hcross l hl c hc)
    have hg := card_le_card (subset_union_left (s₁ := G) (s₂ := H))
    have hh := card_le_card (subset_union_right (s₁ := G) (s₂ := H))
    omega
  · obtain ⟨c,d,hc,hd',hcd⟩ := Finset.one_lt_card_iff.mp (by omega : 1 < (G ∪ H).card)
    have htwo := meet_two_bound hL hα (hu hc) (hu hd') hcd hF
      (fun l hl => ⟨hcross l hl c hc,hcross l hl d hd'⟩)
    omega

theorem cross_three_bound {L F G H : Finset (Finset α)} (hL : LinearTriples L)
    (hα : Fintype.card α = 31) (hF : F ⊆ L) (hG : G ⊆ L) (hH : H ⊆ L)
    (hFG : Cross F G) (hFH : Cross F H) (hGH : Cross G H)
    (hnFG : (F ∪ G).Nonempty) (hnFH : (F ∪ H).Nonempty)
    (hnGH : (G ∪ H).Nonempty) : F.card + G.card + H.card ≤ 45 := by
  classical
  by_cases hf : Cross F F
  · by_cases hg : Cross G G
    · by_cases hh : Cross H H
      · have := intersecting_bound hL hα hF hf
        have := intersecting_bound hL hα hG hg
        have := intersecting_bound hL hα hH hh
        omega
      · unfold Cross at hh
        push Not at hh
        obtain ⟨a,ha,b,hb,hd⟩ := hh
        have hdis : Disjoint a b := Finset.disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hd)
        have := disjoint_family_bound hL hα hH hF hG (cross_symm hFH) (cross_symm hGH) hnFG ha hb hdis
        omega
    · unfold Cross at hg
      push Not at hg
      obtain ⟨a,ha,b,hb,hd⟩ := hg
      have hdis : Disjoint a b := Finset.disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hd)
      have := disjoint_family_bound hL hα hG hF hH (cross_symm hFG) hGH hnFH ha hb hdis
      omega
  · unfold Cross at hf
    push Not at hf
    obtain ⟨a,ha,b,hb,hd⟩ := hf
    have hdis : Disjoint a b := Finset.disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hd)
    exact disjoint_family_bound hL hα hF hG hH hFG hFH hnGH ha hb hdis

noncomputable section
open QGraphSpectral
open Module

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
local instance : Fintype (Pt (ZMod 2)) := Fintype.ofFinite _
local instance : DecidableEq (Pt (ZMod 2)) := Classical.decEq _

abbrev BinarySpace := V (ZMod 2)

theorem binary_points_injective : Function.Injective (@points (ZMod 2) _ _) := by
  classical
  intro A B he
  apply Submodule.ext
  intro x
  by_cases hx : x = 0
  · simp [hx]
  let p := Projectivization.mk (ZMod 2) x hx
  have hp : p.submodule = Submodule.span (ZMod 2) {x} :=
    Projectivization.submodule_mk _ _
  rw [← Submodule.span_singleton_le_iff_mem,← hp,← mem_points,
    he,mem_points,hp,Submodule.span_singleton_le_iff_mem]

theorem binary_points_inter (A B : Submodule (ZMod 2) BinarySpace) :
    points (A ⊓ B) = points A ∩ points B := by
  ext p
  simp only [mem_inter,mem_points,le_inf_iff]

theorem binary_point_count : Fintype.card (Pt (ZMod 2)) = 31 := by
  rw [point_count]
  norm_num [ZMod.card]

theorem binary_line_size {A : Submodule (ZMod 2) BinarySpace}
    (hA : finrank (ZMod 2) A = 2) : (points A).card = 3 := by
  rw [points_card,hA,pointNumber_two,ZMod.card]

theorem binary_lines_inter_bound {A B : Submodule (ZMod 2) BinarySpace}
    (hA : finrank (ZMod 2) A = 2) (hB : finrank (ZMod 2) B = 2)
    (hne : A ≠ B) : (points A ∩ points B).card ≤ 1 := by
  have hr : finrank (ZMod 2) (A ⊓ B : Submodule (ZMod 2) BinarySpace) ≤ 1 := by
    by_contra! h
    have ha : A ⊓ B = A := Submodule.eq_of_le_of_finrank_le inf_le_left (by omega)
    have hb : A ⊓ B = B := Submodule.eq_of_le_of_finrank_le inf_le_right (by omega)
    exact hne (ha.symm.trans hb)
  rw [← binary_points_inter,points_card]
  exact (pointNumber_mono _ hr).trans (by rw [pointNumber_one])

theorem projective_cross_three_bound
    (F G H : Finset (Submodule (ZMod 2) BinarySpace))
    (hr : ∀ A ∈ F ∪ G ∪ H, finrank (ZMod 2) A = 2)
    (hFG : ∀ A ∈ F, ∀ B ∈ G, ∃ p : Pt (ZMod 2), p.submodule ≤ A ∧ p.submodule ≤ B)
    (hFH : ∀ A ∈ F, ∀ B ∈ H, ∃ p : Pt (ZMod 2), p.submodule ≤ A ∧ p.submodule ≤ B)
    (hGH : ∀ A ∈ G, ∀ B ∈ H, ∃ p : Pt (ZMod 2), p.submodule ≤ A ∧ p.submodule ≤ B)
    (hnFG : (F ∪ G).Nonempty) (hnFH : (F ∪ H).Nonempty)
    (hnGH : (G ∪ H).Nonempty) : F.card + G.card + H.card ≤ 45 := by
  classical
  let L := (F ∪ G ∪ H).image points
  have hL : LinearTriples L := by
    constructor
    · intro a ha
      obtain ⟨A,hA,rfl⟩ := mem_image.mp ha
      exact binary_line_size (hr A hA)
    · intro a ha b hb hab
      obtain ⟨A,hA,rfl⟩ := mem_image.mp ha
      obtain ⟨B,hB,rfl⟩ := mem_image.mp hb
      exact binary_lines_inter_bound (hr A hA) (hr B hB) (fun he => hab (congrArg points he))
  have hf : F.image points ⊆ L := image_subset_image (by intro A hA; exact mem_union_left _ (mem_union_left _ hA))
  have hg : G.image points ⊆ L := image_subset_image (by intro A hA; exact mem_union_left _ (mem_union_right _ hA))
  have hh : H.image points ⊆ L := image_subset_image (by intro A hA; exact mem_union_right _ hA)
  have liftCross (U W : Finset (Submodule (ZMod 2) BinarySpace))
      (hc : ∀ A ∈ U, ∀ B ∈ W, ∃ p : Pt (ZMod 2), p.submodule ≤ A ∧ p.submodule ≤ B) :
      Cross (U.image points) (W.image points) := by
    intro a ha b hb
    obtain ⟨A,hA,rfl⟩ := mem_image.mp ha
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hb
    obtain ⟨p,hp,hq⟩ := hc A hA B hB
    exact ⟨p,mem_inter.mpr ⟨(mem_points _ _).mpr hp,(mem_points _ _).mpr hq⟩⟩
  have liftNE (U W : Finset (Submodule (ZMod 2) BinarySpace)) (hc : (U ∪ W).Nonempty) :
      (U.image points ∪ W.image points).Nonempty := by
    rw [← image_union]
    exact hc.image _
  have he := cross_three_bound hL binary_point_count hf hg hh
    (liftCross F G hFG) (liftCross F H hFH) (liftCross G H hGH)
    (liftNE F G hnFG) (liftNE F H hnFH) (liftNE G H hnGH)
  rwa [card_image_of_injective _ binary_points_injective,
    card_image_of_injective _ binary_points_injective,
    card_image_of_injective _ binary_points_injective] at he

end
end FiniteGeometry.CrossIntersectingLines
