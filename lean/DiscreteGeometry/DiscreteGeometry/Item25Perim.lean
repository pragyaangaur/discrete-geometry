import DiscreteGeometry.Item25Conv

/-!
# Item 25: equality in the perimeter bound forces a lattice hexagon

**Theorem (`perimeter_eq_iff`).** A polyhex with `n` cells and `p` boundary edges has hull area
`n + (p − 6)/12` exactly when it is a lattice hexagon.

The lower bound of `Item25.lean` runs through the chain

  `area conv P ≥ n + ∑_H fan(H) ≥ n + R/6 ≥ n + (p − 6)/12`.

If the two ends agree, every fan is tight and `E − T = n − 1`, where `E` counts adjacent pairs and
`T` counts triangles of three cells (`perim_eq_facts`). Rows are then intervals:

1. The hull contains every cell lying between two cells of one row (`cell_between_subset`), since
   that cell is a convex combination of the two end cells.
2. A gap cell `G` of a row is therefore covered by the hull, which adds a full cell to the bound
   (`hull_ge_fan_gap`). With equality this forces a fan of area one at `G`, so all six neighbours
   of `G` lie in `P`.
3. Such a hole is impossible. Adding `G` to `P` gives a polyhex with one more cell, six more
   adjacent pairs and six more triangles, and the count `n − 1 ≤ E − T` for it contradicts
   `E − T = n − 1` (`no_hole`).

With rows as intervals and tight fans, `latticeHex_of_rows` from `Item25Conv.lean` gives a lattice
hexagon. Conversely a lattice hexagon has hull area `n + L/6`, which forces `R = L` and then
`p − 6 = 2R = 2L`.
-/

namespace DiscreteGeometry.Item25

open Polyhex MeasureTheory Set

/-! ### The hull covers the cells between two cells of a row -/

/-- **Cells between two cells of a row lie in the hull.** -/
lemma cell_between_subset {S : Finset Cell} {x z w y : ℤ} (hx : (x, y) ∈ S) (hz : (z, y) ∈ S)
    (hxw : x ≤ w) (hwz : w ≤ z) : cell (w, y) ⊆ convexHull ℝ (region S) := by
  intro q hq
  obtain ⟨h, hh, rfl⟩ := hq
  rcases eq_or_lt_of_le (hxw.trans hwz) with e | hlt
  · have : w = x := by omega
    subst this
    exact cell_subset_hull hx ⟨h, hh, rfl⟩
  · have hpos : (0 : ℝ) < z - x := by
      have : (x : ℝ) < z := by exact_mod_cast hlt
      linarith
    have hxw' : (x : ℝ) ≤ w := by exact_mod_cast hxw
    have hwz' : (w : ℝ) ≤ z := by exact_mod_cast hwz
    set t : ℝ := ((z : ℝ) - w) / (z - x) with ht
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hpos.le
    have ht1 : t ≤ 1 := (div_le_one hpos).mpr (by linarith)
    have h1 := cell_subset_hull hx ⟨h, hh, rfl⟩
    have h2 := cell_subset_hull hz ⟨h, hh, rfl⟩
    have hc := (convex_convexHull ℝ (region S)) h1 h2 ht0 (sub_nonneg.mpr ht1) (by ring)
    convert hc using 1
    have key : (w : ℝ) = t * x + (1 - t) * z := by
      rw [ht]; field_simp; ring
    ext
    · simp only [vadd_eq_add, Prod.fst_add, toPlane_fst, Prod.smul_fst, smul_eq_mul]
      rw [key]; ring
    · simp only [vadd_eq_add, Prod.snd_add, toPlane_snd, Prod.smul_snd, smul_eq_mul]
      ring

/-! ### A covered outside cell adds a full cell to the bound -/

/-- If the hull covers an outside cell `G`, it gains a full cell there. -/
theorem hull_ge_fan_gap (S : Finset Cell) {G : Cell} (hG : G ∉ S)
    (hsub : cell G ⊆ convexHull ℝ (region S)) :
    ENNReal.ofReal (S.card + (∑ H ∈ (nbhd S \ S).erase G, (fanInt (pat S H) : ℝ)) / 18 + 1)
      ≤ volume (convexHull ℝ (region S)) := by
  classical
  set K := convexHull ℝ (region S) with hKdef
  set X := (nbhd S \ S).erase G with hX
  have hKm : MeasurableSet K := (isCompact_hull S).isClosed.measurableSet
  set U := S ∪ insert G X with hUdef
  have hU : volume (⋃ c ∈ U, K ∩ cell c) = ∑ c ∈ U, volume (K ∩ cell c) := by
    apply measure_biUnion_finset₀
    · intro c _ d _ hcd
      show volume ((K ∩ cell c) ∩ (K ∩ cell d)) = 0
      refine measure_mono_null ?_ (volume_cell_inter hcd)
      intro x hx; exact ⟨hx.1.2, hx.2.2⟩
    · intro c _; exact (hKm.inter (isCompact_cell c).isClosed.measurableSet).nullMeasurableSet
  have hle : volume (⋃ c ∈ U, K ∩ cell c) ≤ volume K :=
    measure_mono (iUnion₂_subset fun c _ => inter_subset_left)
  have hdisj : Disjoint S (insert G X) := by
    rw [Finset.disjoint_insert_right]
    refine ⟨hG, ?_⟩
    rw [Finset.disjoint_left]
    intro c hc hcX
    exact (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hcX)).2 hc
  have hGX : G ∉ X := by simp [hX]
  rw [hU, Finset.sum_union hdisj, Finset.sum_insert hGX] at hle
  have hS : ∑ c ∈ S, volume (K ∩ cell c) = S.card := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [inter_eq_right.mpr (cell_subset_hull hc), volume_cell, Nat.cast_one]
  have hGv : volume (K ∩ cell G) = 1 := by rw [inter_eq_right.mpr hsub, volume_cell]
  have hB : ENNReal.ofReal ((∑ H ∈ X, (fanInt (pat S H) : ℝ)) / 18)
      ≤ ∑ c ∈ X, volume (K ∩ cell c) := by
    rw [Finset.sum_div, ENNReal.ofReal_sum_of_nonneg (fun H _ => by
      have : (0 : ℝ) ≤ fanInt (pat S H) := by exact_mod_cast fanInt_nonneg _
      positivity)]
    exact Finset.sum_le_sum fun c _ => cell_inter_fan S c
  rw [hS, hGv] at hle
  have hnn : (0 : ℝ) ≤ (∑ H ∈ X, (fanInt (pat S H) : ℝ)) / 18 := by
    have : (0 : ℝ) ≤ ∑ H ∈ X, (fanInt (pat S H) : ℝ) :=
      Finset.sum_nonneg fun H _ => by exact_mod_cast fanInt_nonneg _
    positivity
  rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_add (by positivity) hnn,
    ENNReal.ofReal_natCast, ENNReal.ofReal_one]
  calc (S.card : ENNReal) + ENNReal.ofReal ((∑ H ∈ X, (fanInt (pat S H) : ℝ)) / 18) + 1
      ≤ S.card + (1 + ∑ c ∈ X, volume (K ∩ cell c)) := by
        rw [add_comm (1 : ENNReal), ← add_assoc]; gcongr
    _ ≤ volume K := hle

/-! ### Equality in the perimeter bound -/

/-- **The links of the chain are equalities.** -/
theorem perim_eq_facts (S : Finset Cell) (hS : IsPolyhex S)
    (hv : volume (convexHull ℝ (region S)) = ENNReal.ofReal (S.card + ((perim S : ℝ) - 6) / 12)) :
    (∑ H ∈ nbhd S \ S, (fanInt (pat S H) : ℝ)) / 18 = ((perim S : ℝ) - 6) / 12 ∧
      (∀ H ∈ nbhd S \ S, fanInt (pat S H) = 3 * (rf S H : ℤ)) ∧
      (S.card : ℤ) + (tcount S (1, 0) (0, 1) + tcount S (1, -1) (1, 0))
        = pcount S (1, 0) + pcount S (0, 1) + pcount S (1, -1) + 1 := by
  have hf := hull_ge_fan S
  have hn : 1 ≤ S.card := Finset.card_pos.mpr hS.1
  have hpos : (0 : ℝ) ≤ S.card + ((perim S : ℝ) - 6) / 12 := by
    have : (1 : ℝ) ≤ S.card := by exact_mod_cast hn
    have : (0 : ℝ) ≤ perim S := Nat.cast_nonneg _
    linarith
  rw [hv, ENNReal.ofReal_le_ofReal_iff hpos] at hf
  have hRp := reflex_ge_perimeter S hS
  have hterm : ∀ H ∈ nbhd S \ S, 3 * (rf S H : ℤ) ≤ fanInt (pat S H) := fun H _ => by
    rw [rf_eq]; exact fan_check _
  have hsumZ : 3 * (reflexCount S : ℤ) ≤ ∑ H ∈ nbhd S \ S, fanInt (pat S H) := by
    unfold reflexCount; push_cast; rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
  have hR : 2 * (∑ H ∈ nbhd S \ S, fanInt (pat S H) : ℤ) ≤ 3 * ((perim S : ℤ) - 6) := by
    have : ((2 * ∑ H ∈ nbhd S \ S, fanInt (pat S H) : ℤ) : ℝ) ≤ 3 * ((perim S : ℝ) - 6) := by
      push_cast; linarith
    exact_mod_cast this
  have hsum : (∑ H ∈ nbhd S \ S, fanInt (pat S H) : ℤ) * 2 = 3 * ((perim S : ℤ) - 6) := by omega
  refine ⟨?_, ?_, ?_⟩
  · have : ((∑ H ∈ nbhd S \ S, fanInt (pat S H) : ℤ) : ℝ) * 2 = 3 * ((perim S : ℝ) - 6) := by
      exact_mod_cast hsum
    push_cast at this
    linarith
  · have hzero : ∑ H ∈ nbhd S \ S, (fanInt (pat S H) - 3 * (rf S H : ℤ)) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      have : (∑ H ∈ nbhd S \ S, (rf S H : ℤ)) = reflexCount S := by
        unfold reflexCount; push_cast; rfl
      rw [this]; omega
    intro H hH
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun H hH => sub_nonneg.mpr (hterm H hH))).mp
      hzero H hH
    omega
  · have h3 := reflexCount_eq S
    have h4 := perim_eq S
    have h2 := triangles_le S hS
    omega

/-! ### No holes -/

lemma pcount_insert_hole {S : Finset Cell} {G : Cell} (hG : G ∉ S) {u : Cell} (hu : u ≠ 0)
    (h1 : G + u ∈ S) (h2 : G - u ∈ S) : pcount (insert G S) u = pcount S u + 2 := by
  classical
  unfold pcount
  rw [Finset.card_filter, Finset.card_filter, Finset.sum_insert hG]
  have hGu : G + u ∈ insert G S := Finset.mem_insert_of_mem h1
  rw [if_pos hGu]
  have hpt : ∀ c ∈ S, (if c + u ∈ insert G S then 1 else 0) =
      (if c + u ∈ S then 1 else 0) + (if c = G - u then 1 else 0) := by
    intro c hc
    by_cases e : c = G - u
    · subst e
      have : G - u + u = G := by abel
      simp [this, hG]
    · have : c + u ≠ G := fun h => e (by rw [← h]; abel)
      simp [Finset.mem_insert, this, e]
  rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_ite_eq' S (G - u), if_pos h2]
  ring

lemma tcount_insert_hole {S : Finset Cell} {G : Cell} (hG : G ∉ S) {a b : Cell}
    (hab : a ≠ b) (ha : a ≠ 0) (hb : b ≠ 0)
    (h1 : G + a ∈ S) (h2 : G + b ∈ S) (h3 : G - a + b ∈ S) (h4 : G - b + a ∈ S) (h5 : G - a ∈ S)
    (h6 : G - b ∈ S) : tcount (insert G S) a b = tcount S a b + 3 := by
  classical
  unfold tcount
  rw [Finset.card_filter, Finset.card_filter, Finset.sum_insert hG]
  rw [if_pos ⟨Finset.mem_insert_of_mem h1, Finset.mem_insert_of_mem h2⟩]
  have hpt : ∀ c ∈ S, (if c + a ∈ insert G S ∧ c + b ∈ insert G S then 1 else 0) =
      (if c + a ∈ S ∧ c + b ∈ S then 1 else 0) + (if c = G - a then 1 else 0) +
        (if c = G - b then 1 else 0) := by
    intro c hc
    by_cases ea : c = G - a
    · subst ea
      have e1 : G - a + a = G := by abel
      have e2 : G - a ≠ G - b := fun h => hab (by simpa using h)
      simp [e1, hG, h3, e2]
    · by_cases eb : c = G - b
      · subst eb
        have e1 : G - b + b = G := by abel
        simp [e1, hG, h4, ea]
      · have na : c + a ≠ G := fun h => ea (by rw [← h]; abel)
        have nb' : c + b ≠ G := fun h => eb (by rw [← h]; abel)
        simp [Finset.mem_insert, na, nb', ea, eb]
  rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq' S (G - a), Finset.sum_ite_eq' S (G - b), if_pos h5, if_pos h6]
  ring

lemma isPolyhex_insert {S : Finset Cell} (hS : IsPolyhex S) {G c : Cell} (hc : c ∈ S)
    (hGc : c - G ∈ units) : IsPolyhex (insert G S) := by
  classical
  refine ⟨Finset.insert_nonempty _ _, ?_⟩
  rw [Finset.coe_insert, Set.insert_eq]
  refine SimpleGraph.connected_induce_union (v := G) (w := c) ?_ hS.2.preconnected rfl hc hGc
  intro x y
  have hx := x.2; have hy := y.2
  rw [Set.mem_singleton_iff] at hx hy
  have : x = y := Subtype.ext (hx.trans hy.symm)
  rw [this]

/-- **No holes.** If `E − T = n − 1` then no cell outside `S` has all six neighbours in `S`. -/
lemma no_hole (S : Finset Cell) (hS : IsPolyhex S)
    (hET : (S.card : ℤ) + (tcount S (1, 0) (0, 1) + tcount S (1, -1) (1, 0))
        = pcount S (1, 0) + pcount S (0, 1) + pcount S (1, -1) + 1)
    {G : Cell} (hG : G ∉ S) (hall : ∀ j : Fin 6, G + nb j ∈ S) : False := by
  have n0 := hall 0; have n1 := hall 1; have n2 := hall 2
  have n3 := hall 3; have n4 := hall 4; have n5 := hall 5
  simp only [nb, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at n0 n1 n2 n3 n4 n5
  have hS' := isPolyhex_insert (G := G) hS n0 (by simp [units])
  have t := triangles_le (insert G S) hS'
  have m : ∀ v : Cell, G - v = G + -v := fun v => sub_eq_add_neg _ _
  have e0 := pcount_insert_hole hG (u := (1, 0)) (by decide) n0 (by rw [m]; exact n3)
  have e1 := pcount_insert_hole hG (u := (0, 1)) (by decide) n1 (by rw [m]; exact n4)
  have e2 := pcount_insert_hole hG (u := (1, -1)) (by decide) n5 (by rw [m]; exact n2)
  have f0 := tcount_insert_hole hG (a := (1, 0)) (b := (0, 1)) (by decide) (by decide) (by decide)
    n0 n1 (by rw [show G - (1, 0) + (0, 1) = G + (-1, 1) by ext <;> simp <;> ring]; exact n2)
    (by rw [show G - (0, 1) + (1, 0) = G + (1, -1) by ext <;> simp <;> ring]; exact n5)
    (by rw [m]; exact n3) (by rw [m]; exact n4)
  have f1 := tcount_insert_hole hG (a := (1, -1)) (b := (1, 0)) (by decide) (by decide) (by decide)
    n5 n0 (by rw [show G - (1, -1) + (1, 0) = G + (0, 1) by ext <;> simp <;> ring]; exact n1)
    (by rw [show G - (1, 0) + (1, -1) = G + (0, -1) by ext <;> simp <;> ring]; exact n4)
    (by rw [m]; exact n2) (by rw [m]; exact n3)
  rw [Finset.card_insert_of_notMem hG, e0, e1, e2, f0, f1] at t
  push_cast at t
  omega

/-! ### The theorem -/

/-- **Rows are intervals** under equality in the perimeter bound. -/
lemma row_interval_perim (S : Finset Cell) (hS : IsPolyhex S)
    (hv : volume (convexHull ℝ (region S)) = ENNReal.ofReal (S.card + ((perim S : ℝ) - 6) / 12))
    {x z w y : ℤ} (hx : (x, y) ∈ S) (hz : (z, y) ∈ S) (hxw : x ≤ w) (hwz : w ≤ z) :
    (w, y) ∈ S := by
  classical
  by_contra hG
  obtain ⟨hsum, htight, hET⟩ := perim_eq_facts S hS hv
  have hge := hull_ge_fan_gap S hG (cell_between_subset hx hz hxw hwz)
  rw [hv] at hge
  have hn : (0 : ℝ) ≤ S.card + (∑ H ∈ (nbhd S \ S).erase (w, y), (fanInt (pat S H) : ℝ)) / 18 + 1 := by
    have : (0 : ℝ) ≤ ∑ H ∈ (nbhd S \ S).erase (w, y), (fanInt (pat S H) : ℝ) :=
      Finset.sum_nonneg fun H _ => by exact_mod_cast fanInt_nonneg _
    positivity
  have hpos : (0 : ℝ) ≤ S.card + ((perim S : ℝ) - 6) / 12 := by
    have : (1 : ℝ) ≤ S.card := by exact_mod_cast Finset.card_pos.mpr hS.1
    have : (0 : ℝ) ≤ perim S := Nat.cast_nonneg _
    linarith
  rw [ENNReal.ofReal_le_ofReal_iff hpos] at hge
  by_cases hmem : (w, y) ∈ nbhd S \ S
  · have hsplit := Finset.add_sum_erase (nbhd S \ S) (fun H => (fanInt (pat S H) : ℝ)) hmem
    have h18 : (18 : ℝ) ≤ fanInt (pat S (w, y)) := by linarith
    have h18' : (18 : ℤ) ≤ fanInt (pat S (w, y)) := by exact_mod_cast h18
    have ht := htight _ hmem
    have hrf : rf S (w, y) ≤ 6 := by
      unfold rf
      exact (Finset.card_le_univ _).trans (by simp)
    have h6 : rf S (w, y) = 6 := by omega
    apply no_hole S hS hET hG
    intro j
    have hfull : (Finset.univ.filter fun j : Fin 6 =>
        (w, y) + nb j ∈ S ∧ (w, y) + nb (j + 1) ∈ S) = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Fintype.card_fin]
      exact h6
    have := Finset.mem_univ j
    rw [← hfull, Finset.mem_filter] at this
    exact this.2.1
  · have he : (nbhd S \ S).erase (w, y) = nbhd S \ S := Finset.erase_eq_of_notMem hmem
    rw [he] at hge
    linarith

/-- **Item 25, the perimeter bound with its equality case.** A polyhex with `n` cells and `p`
boundary edges has hull area `n + (p − 6)/12` exactly when it is a lattice hexagon. -/
theorem perimeter_eq_iff (S : Finset Cell) (hS : IsPolyhex S) :
    volume (convexHull ℝ (region S)) = ENNReal.ofReal (S.card + ((perim S : ℝ) - 6) / 12) ↔
      IsLatticeHex S := by
  constructor
  · intro hv
    obtain ⟨-, htight, -⟩ := perim_eq_facts S hS hv
    exact latticeHex_of_rows S hS (fun hx hz hxw hwz => row_interval_perim S hS hv hx hz hxw hwz)
      htight
  · intro hL
    have hv := latticeHex_hull hL
    have hr := hull_ge_reflex S
    rw [hv, ENNReal.ofReal_le_ofReal_iff (by
      have := latPerim_nonneg hS.1
      have : (0 : ℝ) ≤ latPerim S := by exact_mod_cast this
      positivity)] at hr
    have hRL := reflex_ge_width S hS
    have hR : (reflexCount S : ℤ) ≤ latPerim S := by
      have : ((reflexCount S : ℤ) : ℝ) ≤ ((latPerim S : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have h1 := pairs_le S hS
    have h2 := triangles_le S hS
    have h3 := reflexCount_eq S
    have h4 := perim_eq S
    have hp : (perim S : ℤ) - 6 = 2 * latPerim S := by omega
    rw [hv]
    congr 1
    have : ((perim S : ℤ) : ℝ) - 6 = 2 * ((latPerim S : ℤ) : ℝ) := by exact_mod_cast hp
    push_cast at this
    linarith

end DiscreteGeometry.Item25
