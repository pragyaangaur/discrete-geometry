import FiniteGeometry.AsymmetricCover

namespace FiniteGeometry.AsymmetricCoverEight

open scoped BigOperators
open FiniteGeometry.AsymmetricCover

/-- A set of codewords on `Fin 8` has triangle slack 0 when the sum of triple counts
across layers 3, 4, and 5 equals `Nat.choose 8 3 = 56`. -/
def TriangleSlackZero (C : Finset (Finset (Fin 8))) : Prop :=
  layer C 3 + 4 * layer C 4 + 10 * layer C 5 = 56

/-- Every 3-subset of `Fin 8` is covered by at least one codeword in layers 3, 4, or 5. -/
private theorem triple_covered_by_345 {C : Finset (Finset (Fin 8))}
    (hC : Covers Finset.univ C) {t : Finset (Fin 8)} (ht : t.card = 3) :
    ∃ c ∈ C, (c.card = 3 ∨ c.card = 4 ∨ c.card = 5) ∧ t ⊆ c := by
  obtain ⟨c, hc, htc, hcc⟩ := hC.2 t (Finset.subset_univ t)
  have hlo : 3 ≤ c.card := by
    have := Finset.card_le_card htc
    omega
  exact ⟨c, hc, by omega, htc⟩

/-- In a triangle-slack-0 cover, no two distinct codewords in layers 3, 4, or 5
can share a 3-subset (hence their intersection has cardinality at most 2). -/
theorem inter_card_le_two_of_triSlack0 {C : Finset (Finset (Fin 8))}
    (hC : Covers Finset.univ C) (hslack : TriangleSlackZero C)
    {c1 c2 : Finset (Fin 8)} (h1 : c1 ∈ C) (h2 : c2 ∈ C)
    (hw1 : c1.card = 3 ∨ c1.card = 4 ∨ c1.card = 5)
    (hw2 : c2.card = 3 ∨ c2.card = 4 ∨ c2.card = 5)
    (hne : c1 ≠ c2) : (c1 ∩ c2).card ≤ 2 := by
  classical
  by_contra hgt
  have h3 : 3 ≤ (c1 ∩ c2).card := by omega
  obtain ⟨t, htSub, htCard⟩ := Finset.exists_subset_card_eq h3
  let C345 : Finset (Finset (Fin 8)) := C.filter (fun c => c.card = 3 ∨ c.card = 4 ∨ c.card = 5)
  let T : Finset (Finset (Fin 8)) := (Finset.univ : Finset (Fin 8)).powersetCard 3
  let T' : Finset (Finset (Fin 8)) := T.erase t
  have hTCard : T.card = 56 := by simp [T, Finset.card_powersetCard]; decide
  have htMem : t ∈ T := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ t, htCard⟩
  have hT'Card : T'.card = 55 := by rw [Finset.card_erase_of_mem htMem, hTCard]
  -- Count pairs `(c, s)` with `c ∈ C345`, `s ∈ T`, `s ⊆ c`.
  let sumAll : ℕ := ∑ c ∈ C345, (c.powersetCard 3).card
  have hSumEq : sumAll = 56 := by
    have hdisj34 : Disjoint (C.filter (fun c => c.card = 3)) (C.filter (fun c => c.card = 4)) := by
      rw [Finset.disjoint_left]; intro c a b
      have := (Finset.mem_filter.mp a).2; have := (Finset.mem_filter.mp b).2; omega
    have hdisj345 : Disjoint (C.filter (fun c => c.card = 3) ∪ C.filter (fun c => c.card = 4))
        (C.filter (fun c => c.card = 5)) := by
      rw [Finset.disjoint_left]; intro c a b
      have hb := (Finset.mem_filter.mp b).2
      rcases Finset.mem_union.mp a with ha | ha <;>
        (have := (Finset.mem_filter.mp ha).2; omega)
    have hU : C345 = (C.filter (fun c => c.card = 3) ∪ C.filter (fun c => c.card = 4)) ∪
        C.filter (fun c => c.card = 5) := by
      ext c; simp only [C345, Finset.mem_filter, Finset.mem_union]; tauto
    show ∑ c ∈ C345, (c.powersetCard 3).card = 56
    rw [hU, Finset.sum_union hdisj345, Finset.sum_union hdisj34]
    have s3 : ∑ c ∈ C.filter (fun c => c.card = 3), (c.powersetCard 3).card = layer C 3 := by
      have hc : ∑ c ∈ C.filter (fun c => c.card = 3), (c.powersetCard 3).card =
          ∑ _c ∈ C.filter (fun c => c.card = 3), 1 := by
        apply Finset.sum_congr rfl; intro c hc
        rw [Finset.card_powersetCard, (Finset.mem_filter.mp hc).2]; decide
      rw [hc, Finset.sum_const, smul_eq_mul, mul_one]; rfl
    have s4 : ∑ c ∈ C.filter (fun c => c.card = 4), (c.powersetCard 3).card = 4 * layer C 4 := by
      have hc : ∑ c ∈ C.filter (fun c => c.card = 4), (c.powersetCard 3).card =
          ∑ _c ∈ C.filter (fun c => c.card = 4), 4 := by
        apply Finset.sum_congr rfl; intro c hc
        rw [Finset.card_powersetCard, (Finset.mem_filter.mp hc).2]; decide
      rw [hc, Finset.sum_const, smul_eq_mul, mul_comm]; rfl
    have s5 : ∑ c ∈ C.filter (fun c => c.card = 5), (c.powersetCard 3).card = 10 * layer C 5 := by
      have hc : ∑ c ∈ C.filter (fun c => c.card = 5), (c.powersetCard 3).card =
          ∑ _c ∈ C.filter (fun c => c.card = 5), 10 := by
        apply Finset.sum_congr rfl; intro c hc
        rw [Finset.card_powersetCard, (Finset.mem_filter.mp hc).2]; decide
      rw [hc, Finset.sum_const, smul_eq_mul, mul_comm]; rfl
    rw [s3, s4, s5]
    exact hslack
  -- Every triple in T is covered by some c ∈ C345, and t is covered by at least two (c1, c2).
  have hSwap : sumAll = ∑ s ∈ T, (C345.filter (fun c => s ⊆ c)).card := by
    unfold sumAll
    have h1 : ∀ c ∈ C345, (c.powersetCard 3).card = (T.filter (fun s => s ⊆ c)).card := by
      intro c _
      congr 1; ext s
      simp only [T, Finset.mem_powersetCard, Finset.mem_filter, Finset.subset_univ, true_and]
      tauto
    rw [Finset.sum_congr rfl h1]
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  have hAtLeastOne : ∀ s ∈ T', 1 ≤ (C345.filter (fun c => s ⊆ c)).card := by
    intro s hs
    have hsT := Finset.mem_of_mem_erase hs
    have hsCard := (Finset.mem_powersetCard.mp hsT).2
    obtain ⟨c, hc, hw, hsc⟩ := triple_covered_by_345 hC hsCard
    exact Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hc, hw⟩, hsc⟩⟩
  have hAtLeastTwo : 2 ≤ (C345.filter (fun c => t ⊆ c)).card := by
    have hm1 : c1 ∈ C345.filter (fun c => t ⊆ c) :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨h1, hw1⟩, htSub.trans Finset.inter_subset_left⟩
    have hm2 : c2 ∈ C345.filter (fun c => t ⊆ c) :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨h2, hw2⟩, htSub.trans Finset.inter_subset_right⟩
    have hsub : ({c1, c2} : Finset (Finset (Fin 8))) ⊆ C345.filter (fun c => t ⊆ c) := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hm1
      · exact (Finset.mem_singleton.mp hx) ▸ hm2
    calc 2 = ({c1, c2} : Finset (Finset (Fin 8))).card := by
            rw [Finset.card_pair hne]
      _ ≤ (C345.filter (fun c => t ⊆ c)).card := Finset.card_le_card hsub
  have hGe57 : 57 ≤ ∑ s ∈ T, (C345.filter (fun c => s ⊆ c)).card := by
    rw [← Finset.add_sum_erase T _ htMem]
    have hRest : 55 ≤ ∑ s ∈ T', (C345.filter (fun c => s ⊆ c)).card := by
      calc 55 = ∑ _s ∈ T', 1 := by simp [hT'Card]
        _ ≤ ∑ s ∈ T', (C345.filter (fun c => s ⊆ c)).card := Finset.sum_le_sum hAtLeastOne
    dsimp only [T'] at hRest
    omega
  omega

/-- Mod-3 elimination: if `TriangleSlackZero C` and `0 < layer C 3 < 3`, no cover exists.
Eliminates `001263631`, `001263541`, and `001263451`. -/
theorem no_cover_triSlack0_a3_lt3 {C : Finset (Finset (Fin 8))}
    (hC : Covers Finset.univ C) (hslack : TriangleSlackZero C)
    (hpos : 0 < layer C 3) (hlt : layer C 3 < 3) : False := by
  classical
  let C345 : Finset (Finset (Fin 8)) := C.filter (fun c => c.card = 3 ∨ c.card = 4 ∨ c.card = 5)
  -- Pick any vertex x in a 3-word.
  have h3ne : (C.filter (fun c => c.card = 3)).Nonempty :=
    Finset.card_pos.mp hpos
  obtain ⟨w0, hw0⟩ := h3ne
  obtain ⟨hw0C, hw0Card⟩ := Finset.mem_filter.mp hw0
  obtain ⟨x, hx0⟩ := Finset.card_pos.mp (by omega : 0 < w0.card)
  -- Every 2-subset of `univ.erase x` (21 total) extends with x to a unique 3-subset covered uniquely by C345.
  let P2 : Finset (Finset (Fin 8)) := (Finset.univ.erase x).powersetCard 2
  have hP2Card : P2.card = 21 := by
    simp [P2, Finset.card_powersetCard, Finset.card_erase_of_mem]; decide
  have hCov : ∀ p ∈ P2, ∃ c ∈ C345, x ∈ c ∧ p ⊆ c := by
    intro p hp
    have hpSub : p ⊆ Finset.univ.erase x := (Finset.mem_powersetCard.mp hp).1
    have hpCard : p.card = 2 := (Finset.mem_powersetCard.mp hp).2
    have hxn : x ∉ p := fun h => (Finset.mem_erase.mp (hpSub h)).1 rfl
    have htCard : (insert x p).card = 3 := by rw [Finset.card_insert_of_notMem hxn, hpCard]
    obtain ⟨c, hc, hw, hsub⟩ := triple_covered_by_345 hC htCard
    refine ⟨c, Finset.mem_filter.mpr ⟨hc, hw⟩, hsub (Finset.mem_insert_self x p), ?_⟩
    exact (Finset.subset_insert x p).trans hsub
  have hUniq : ∀ p ∈ P2, ∀ c1 ∈ C345, ∀ c2 ∈ C345,
      x ∈ c1 → p ⊆ c1 → x ∈ c2 → p ⊆ c2 → c1 = c2 := by
    intro p hp c1 hc1 c2 hc2 hx1 hp1 hx2 hp2
    by_contra hne
    have hSub : insert x p ⊆ c1 ∩ c2 := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hzp
      · exact Finset.mem_inter.mpr ⟨hx1, hx2⟩
      · exact Finset.mem_inter.mpr ⟨hp1 hzp, hp2 hzp⟩
    have hxn : x ∉ p := fun h => (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hp).1 h)).1 rfl
    have h3 : 3 ≤ (c1 ∩ c2).card := by
      calc 3 = (insert x p).card := by
              rw [Finset.card_insert_of_notMem hxn, (Finset.mem_powersetCard.mp hp).2]
        _ ≤ (c1 ∩ c2).card := Finset.card_le_card hSub
    have h2 := inter_card_le_two_of_triSlack0 hC hslack
      (Finset.mem_filter.mp hc1).1 (Finset.mem_filter.mp hc2).1
      (Finset.mem_filter.mp hc1).2 (Finset.mem_filter.mp hc2).2 hne
    omega
  let Cx : Finset (Finset (Fin 8)) := C345.filter (fun c => x ∈ c)
  have hPartSum : ∑ c ∈ Cx, ((c.erase x).powersetCard 2).card = 21 := by
    have hBiUnion : P2 = Cx.biUnion (fun c => (c.erase x).powersetCard 2) := by
      ext p
      simp only [Finset.mem_biUnion, Cx, Finset.mem_filter, Finset.mem_powersetCard]
      constructor
      · intro hp
        obtain ⟨c, hc, hxc, hpc⟩ := hCov p hp
        refine ⟨c, ⟨hc, hxc⟩, ?_, (Finset.mem_powersetCard.mp hp).2⟩
        intro z hz
        exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hp).1 hz)).1, hpc hz⟩
      · rintro ⟨c, ⟨_, _⟩, hpSub, hpCard⟩
        refine Finset.mem_powersetCard.mpr ⟨?_, hpCard⟩
        intro z hz
        exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (hpSub hz)).1, Finset.mem_univ z⟩
    have hDisj : Set.PairwiseDisjoint (Cx : Set (Finset (Fin 8))) (fun c => (c.erase x).powersetCard 2) := by
      intro c1 hc1 c2 hc2 hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have hpSub1 := (Finset.mem_powersetCard.mp hp1).1
      have hpCard := (Finset.mem_powersetCard.mp hp1).2
      have hpP2 : p ∈ P2 := Finset.mem_powersetCard.mpr
        ⟨fun z hz => Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (hpSub1 hz)).1, Finset.mem_univ z⟩, hpCard⟩
      have hpc1 : p ⊆ c1 := hpSub1.trans (Finset.erase_subset x c1)
      have hpc2 : p ⊆ c2 := (Finset.mem_powersetCard.mp hp2).1.trans (Finset.erase_subset x c2)
      exact hne (hUniq p hpP2 c1 (Finset.mem_filter.mp hc1).1 c2 (Finset.mem_filter.mp hc2).1
        (Finset.mem_filter.mp hc1).2 hpc1 (Finset.mem_filter.mp hc2).2 hpc2)
    rw [← hP2Card, hBiUnion, Finset.card_biUnion hDisj]
  -- Split Cx by weight: 3 contributes 1, 4 contributes 3, 5 contributes 6.
  let d3 := (Cx.filter (fun c => c.card = 3)).card
  let d4 := (Cx.filter (fun c => c.card = 4)).card
  let d5 := (Cx.filter (fun c => c.card = 5)).card
  have hMod : d3 + 3 * d4 + 6 * d5 = 21 := by
    have hdisj34 : Disjoint (Cx.filter (fun c => c.card = 3)) (Cx.filter (fun c => c.card = 4)) := by
      rw [Finset.disjoint_left]; intro c a b
      have := (Finset.mem_filter.mp a).2; have := (Finset.mem_filter.mp b).2; omega
    have hdisj345 : Disjoint (Cx.filter (fun c => c.card = 3) ∪ Cx.filter (fun c => c.card = 4))
        (Cx.filter (fun c => c.card = 5)) := by
      rw [Finset.disjoint_left]; intro c a b
      have hb := (Finset.mem_filter.mp b).2
      rcases Finset.mem_union.mp a with ha | ha <;> (have := (Finset.mem_filter.mp ha).2; omega)
    have hU : Cx = (Cx.filter (fun c => c.card = 3) ∪ Cx.filter (fun c => c.card = 4)) ∪
        Cx.filter (fun c => c.card = 5) := by
      ext c; simp only [Cx, C345, Finset.mem_filter, Finset.mem_union]; tauto
    have s3 : ∑ c ∈ Cx.filter (fun c => c.card = 3), ((c.erase x).powersetCard 2).card = d3 := by
      have hc : ∑ c ∈ Cx.filter (fun c => c.card = 3), ((c.erase x).powersetCard 2).card =
          ∑ _c ∈ Cx.filter (fun c => c.card = 3), 1 := by
        apply Finset.sum_congr rfl; intro c hc
        have hxMem : x ∈ c := (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).2
        rw [Finset.card_powersetCard, Finset.card_erase_of_mem hxMem, (Finset.mem_filter.mp hc).2]; decide
      rw [hc, Finset.sum_const, smul_eq_mul, mul_one]
    have s4 : ∑ c ∈ Cx.filter (fun c => c.card = 4), ((c.erase x).powersetCard 2).card = 3 * d4 := by
      have hc : ∑ c ∈ Cx.filter (fun c => c.card = 4), ((c.erase x).powersetCard 2).card =
          ∑ _c ∈ Cx.filter (fun c => c.card = 4), 3 := by
        apply Finset.sum_congr rfl; intro c hc
        have hxMem : x ∈ c := (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).2
        rw [Finset.card_powersetCard, Finset.card_erase_of_mem hxMem, (Finset.mem_filter.mp hc).2]; decide
      rw [hc, Finset.sum_const, smul_eq_mul, mul_comm]
    have s5 : ∑ c ∈ Cx.filter (fun c => c.card = 5), ((c.erase x).powersetCard 2).card = 6 * d5 := by
      have hc : ∑ c ∈ Cx.filter (fun c => c.card = 5), ((c.erase x).powersetCard 2).card =
          ∑ _c ∈ Cx.filter (fun c => c.card = 5), 6 := by
        apply Finset.sum_congr rfl; intro c hc
        have hxMem : x ∈ c := (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).2
        rw [Finset.card_powersetCard, Finset.card_erase_of_mem hxMem, (Finset.mem_filter.mp hc).2]; decide
      rw [hc, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hU, Finset.sum_union hdisj345, Finset.sum_union hdisj34, s3, s4, s5] at hPartSum
    exact hPartSum
  have hd3Pos : 1 ≤ d3 :=
    Finset.card_pos.mpr ⟨w0, Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hw0C, Or.inl hw0Card⟩, hx0⟩, hw0Card⟩⟩
  have hd3Le : d3 ≤ layer C 3 := by
    apply Finset.card_le_card
    intro c hc
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).1).1,
      (Finset.mem_filter.mp hc).2⟩
  omega

/-- Convexity elimination: if `TriangleSlackZero C` and `layer C 5 = 4`, no cover exists.
Eliminates `001434541`, `010434451`, and `001434451`. -/
theorem no_cover_triSlack0_a5_eq4 {C : Finset (Finset (Fin 8))}
    (hC : Covers Finset.univ C) (hslack : TriangleSlackZero C)
    (ha5 : layer C 5 = 4) : False := by
  classical
  let C5 : Finset (Finset (Fin 8)) := C.filter (fun c => c.card = 5)
  have hC5Card : C5.card = 4 := ha5
  -- Upper bound on ordered distinct intersecting pairs: 4 * 3 * 2 = 24.
  have hUpper : ∑ c1 ∈ C5, ∑ c2 ∈ C5.erase c1, (c1 ∩ c2).card ≤ 24 := by
    have hInner : ∀ c1 ∈ C5, ∑ c2 ∈ C5.erase c1, (c1 ∩ c2).card ≤ 6 := by
      intro c1 hc1
      have hterm : ∀ c2 ∈ C5.erase c1, (c1 ∩ c2).card ≤ 2 := by
        intro c2 hc2
        have hne : c1 ≠ c2 := (Finset.mem_erase.mp hc2).1.symm
        exact inter_card_le_two_of_triSlack0 hC hslack
          (Finset.mem_filter.mp hc1).1 (Finset.mem_filter.mp (Finset.mem_of_mem_erase hc2)).1
          (Or.inr (Or.inr (Finset.mem_filter.mp hc1).2))
          (Or.inr (Or.inr (Finset.mem_filter.mp (Finset.mem_of_mem_erase hc2)).2))
          hne
      calc ∑ c2 ∈ C5.erase c1, (c1 ∩ c2).card
          ≤ ∑ _c2 ∈ C5.erase c1, 2 := Finset.sum_le_sum hterm
        _ = (C5.erase c1).card * 2 := by rw [Finset.sum_const, smul_eq_mul]
        _ = 6 := by rw [Finset.card_erase_of_mem hc1, hC5Card]
    calc ∑ c1 ∈ C5, ∑ c2 ∈ C5.erase c1, (c1 ∩ c2).card
        ≤ ∑ _c1 ∈ C5, 6 := Finset.sum_le_sum hInner
      _ = C5.card * 6 := by rw [Finset.sum_const, smul_eq_mul]
      _ = 24 := by rw [hC5Card]
  -- Lower bound by double counting vertex degrees d(x): sum d(x) = 20 => sum d(x)(d(x)-1) >= 32.
  let deg : Fin 8 → ℕ := fun x => (C5.filter (fun c => x ∈ c)).card
  have hSumDeg : ∑ x : Fin 8, deg x = 20 := by
    have hSwap : ∑ x : Fin 8, deg x = ∑ c ∈ C5, c.card := by
      unfold deg
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro c _
      rw [← Finset.card_filter]
      simp
    rw [hSwap]
    have hc : ∑ c ∈ C5, c.card = ∑ _c ∈ C5, 5 :=
      Finset.sum_congr rfl (fun c hc => (Finset.mem_filter.mp hc).2)
    rw [hc, Finset.sum_const, smul_eq_mul, hC5Card]
  have hLowerDeg : 32 ≤ ∑ x : Fin 8, deg x * (deg x - 1) := by
    -- Pointwise quadratic inequality: for any natural d, d*(d-1) >= 4*d - 6.
    have hPt : ∀ d : ℕ, 4 * d ≤ d * (d - 1) + 6 := by
      intro d
      rcases d with _ | _ | _ | _ | d
      · omega
      · omega
      · omega
      · omega
      · simp only [Nat.add_sub_cancel]; nlinarith
    have hSumPt : ∑ x : Fin 8, 4 * deg x ≤ ∑ x : Fin 8, (deg x * (deg x - 1) + 6) :=
      Finset.sum_le_sum (fun x _ => hPt (deg x))
    rw [← Finset.mul_sum, Finset.sum_add_distrib, hSumDeg] at hSumPt
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hSumPt
    omega
  -- Identify ∑_{x} deg(x)*(deg(x)-1) with ∑_{c1 ∈ C5} ∑_{c2 ∈ C5.erase c1} |c1 ∩ c2|.
  have hEq : ∑ c1 ∈ C5, ∑ c2 ∈ C5.erase c1, (c1 ∩ c2).card = ∑ x : Fin 8, deg x * (deg x - 1) := by
    have hL : ∑ c1 ∈ C5, ∑ c2 ∈ C5.erase c1, (c1 ∩ c2).card =
        ∑ x : Fin 8, ∑ c1 ∈ C5, ∑ c2 ∈ C5.erase c1, (if x ∈ c1 ∧ x ∈ c2 then 1 else 0) := by
      have hcard : ∀ c1 c2 : Finset (Fin 8), (c1 ∩ c2).card =
          ∑ x : Fin 8, (if x ∈ c1 ∧ x ∈ c2 then 1 else 0) := by
        intro c1 c2
        rw [← Finset.card_filter]
        congr 1; ext x; simp
      simp_rw [hcard]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro c1 _
      exact Finset.sum_comm
    rw [hL]
    apply Finset.sum_congr rfl; intro x _
    let Cx := C5.filter (fun c => x ∈ c)
    change ∑ c1 ∈ C5, ∑ c2 ∈ C5.erase c1, (if x ∈ c1 ∧ x ∈ c2 then 1 else 0) = Cx.card * (Cx.card - 1)
    have hStep : ∑ c1 ∈ C5, ∑ c2 ∈ C5.erase c1, (if x ∈ c1 ∧ x ∈ c2 then 1 else 0) =
        ∑ c1 ∈ Cx, (Cx.erase c1).card := by
      have hEq1 : ∑ c1 ∈ C5, (if x ∈ c1 then ∑ c2 ∈ C5.erase c1, (if x ∈ c2 then 1 else 0) else 0) =
          ∑ c1 ∈ C5, ∑ c2 ∈ C5.erase c1, (if x ∈ c1 ∧ x ∈ c2 then 1 else 0) := by
        apply Finset.sum_congr rfl; intro c1 _
        by_cases hx1 : x ∈ c1 <;> simp [hx1]
      rw [← hEq1]
      rw [← Finset.sum_filter (s := C5) (p := fun c => x ∈ c)]
      apply Finset.sum_congr rfl; intro c1 _
      rw [← Finset.card_filter]
      congr 1; ext c2
      simp [Cx, Finset.mem_erase, Finset.mem_filter]; tauto
    rw [hStep]
    have hInner : ∀ c1 ∈ Cx, (Cx.erase c1).card = Cx.card - 1 :=
      fun c1 hc1 => Finset.card_erase_of_mem hc1
    rw [Finset.sum_congr rfl hInner, Finset.sum_const, smul_eq_mul]
  omega

end FiniteGeometry.AsymmetricCoverEight
