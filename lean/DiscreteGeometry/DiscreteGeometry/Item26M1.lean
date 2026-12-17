import DiscreteGeometry.Item26Hull

/-!
# Item 26: the exclusion of `m = 1` when `n + 1` is prime

**Theorem (`m_one_composite`).** If a polyomino with `n` cells has hull area `n + 1/2`, then
`n + 1` is composite.

Proof. Index the rows of `P` from the bottom, `i = 0, …, H − 1`; every row between the lowest and
the highest is occupied, since `P` is connected. Let `aᵢ` and `bᵢ` be the first and last cell of
row `i`. The strip of the hull between the heights of row `i` contains the trapezoid spanned by
the lattice points on its two boundary lines, so

  `2 area ≥ ∑ᵢ (2 (bᵢ − aᵢ + 1) + eᵢ)`,

where the excesses `eᵢ` add up to `∑ᵢ (|aᵢ₊₁ − aᵢ| + |bᵢ₊₁ − bᵢ|)` (`strip_bound`, `sum_excess`).
If `2 area = 2n + 1` this forces every row to be an interval and the total variation of the row
ends to be at most one. Variation zero makes `P` a rectangle with hull area `n`. Variation one
means that one end moves by one between two consecutive parts of the rows, and then a triangle
of area `t/2` outside `P` lies in the hull, `t` the number of rows of the shorter part. So
`t = 1` and `P` is a rectangle with at least two rows and two columns minus a corner cell, and
`n + 1` is the product of its sides.
-/

open HullPlane MeasureTheory Set

namespace DiscreteGeometry.Item26

attribute [local instance] Classical.propDecidable

/-! ### Rows of a polyomino -/

/-- The cells of row `y`, by their `x` coordinates. -/
noncomputable def rowF (S : Finset (ℤ × ℤ)) (y : ℤ) : Finset ℤ :=
  (S.filter fun c => c.2 = y).image Prod.fst

lemma mem_rowF {S : Finset (ℤ × ℤ)} {x y : ℤ} : x ∈ rowF S y ↔ (x, y) ∈ S := by
  simp only [rowF, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨c, ⟨hc, hy⟩, hx⟩; rw [← hx, ← hy]; exact hc
  · intro h; exact ⟨(x, y), ⟨h, rfl⟩, rfl⟩

/-- A walk of edge-adjacent cells passes through every row between its ends. -/
lemma walk_rows {S : Finset (ℤ × ℤ)} {u v : (S : Set (ℤ × ℤ))}
    (w : (squareGraph.induce (S : Set (ℤ × ℤ))).Walk u v) :
    ∀ y : ℤ, u.1.2 ≤ y → y ≤ v.1.2 → ∃ z ∈ w.support, z.1.2 = y := by
  induction w with
  | nil => intro y h1 h2; exact ⟨_, SimpleGraph.Walk.start_mem_support _, le_antisymm h1 h2⟩
  | @cons u u' v h w ih =>
    intro y h1 h2
    by_cases hy : u.1.2 = y
    · exact ⟨u, SimpleGraph.Walk.start_mem_support _, hy⟩
    · have hadj : |u.1.1 - u'.1.1| + |u.1.2 - u'.1.2| = 1 := h
      have : u'.1.2 ≤ y := by
        have := abs_le.mp (show |u.1.2 - u'.1.2| ≤ 1 by linarith [abs_nonneg (u.1.1 - u'.1.1)])
        omega
      obtain ⟨z, hz, hzy⟩ := ih y this h2
      exact ⟨z, by simp [hz], hzy⟩

/-- Every row between two occupied rows is occupied. -/
lemma row_nonempty {S : Finset (ℤ × ℤ)} (hS : IsPolyomino S) {c d : ℤ × ℤ} (hc : c ∈ S)
    (hd : d ∈ S) {y : ℤ} (h1 : c.2 ≤ y) (h2 : y ≤ d.2) : (rowF S y).Nonempty := by
  obtain ⟨w⟩ := hS.2.preconnected ⟨c, hc⟩ ⟨d, hd⟩
  obtain ⟨z, -, hz⟩ := walk_rows w y h1 h2
  exact ⟨z.1.1, mem_rowF.mpr (by rw [← hz]; exact z.2)⟩

/-- The four corners of a cell lie in the region. -/
lemma corner_mem {S : Finset (ℤ × ℤ)} {x y : ℤ} (h : (x, y) ∈ S) (u v : ℝ) (hu : u = 0 ∨ u = 1)
    (hv : v = 0 ∨ v = 1) : ((x : ℝ) + u, (y : ℝ) + v) ∈ region S := by
  refine mem_biUnion (x := (x, y)) h ?_
  simp only [cell, mem_prod, mem_Icc]
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> norm_num

/-! ### The strip bound -/

section Strip

variable (y0 : ℤ) (K : ℕ) (a b : ℕ → ℤ)

/-- Left end of the lattice points of the hull on the line at the bottom of row `i`. -/
def lo (i : ℕ) : ℤ := if i = 0 then a 0 else min (a (i - 1)) (a i)
/-- Right end, plus one, on the line at the bottom of row `i`. -/
def hi (i : ℕ) : ℤ := (if i = 0 then b 0 else max (b (i - 1)) (b i)) + 1
/-- Left end on the line at the top of row `i`. -/
def lo' (i : ℕ) : ℤ := if i = K then a i else min (a i) (a (i + 1))
/-- Right end, plus one, on the line at the top of row `i`. -/
def hi' (i : ℕ) : ℤ := (if i = K then b i else max (b i) (b (i + 1))) + 1

/-- The excess of the strip of row `i` over the row. -/
lemma sum_excess :
    ∑ i ∈ Finset.range (K + 1), ((hi b i - lo a i) + (hi' K b i - lo' K a i))
      = ∑ i ∈ Finset.range (K + 1), 2 * (b i - a i + 1)
        + ∑ i ∈ Finset.range K, (|a (i + 1) - a i| + |b (i + 1) - b i|) := by
  set Eb : ℕ → ℤ := fun i => (hi b i - lo a i) - (b i - a i + 1)
  set Et : ℕ → ℤ := fun i => (hi' K b i - lo' K a i) - (b i - a i + 1)
  have hsplit : ∀ i, (hi b i - lo a i) + (hi' K b i - lo' K a i)
      = 2 * (b i - a i + 1) + (Eb i + Et i) := fun i => by simp only [Eb, Et]; ring
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_range_succ' Eb, Finset.sum_range_succ Et]
  have h0 : Eb 0 = 0 := by simp [Eb, lo, hi]; ring
  have hK : Et K = 0 := by simp [Et, lo', hi']; ring
  rw [h0, hK, add_zero, add_zero, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hmem => ?_
  have hik : i ≠ K := by simp at hmem; omega
  simp only [Eb, Et, lo, hi, lo', hi', Nat.succ_ne_zero, ite_false, hik, Nat.add_sub_cancel]
  rcases le_total (a i) (a (i + 1)) with h1 | h1 <;>
  rcases le_total (b i) (b (i + 1)) with h2 | h2 <;>
  · rw [min_def, max_def, abs_eq_max_neg, abs_eq_max_neg]
    simp only [max_def]
    split_ifs <;> omega

lemma pt_mem {S : Finset (ℤ × ℤ)} {x y : ℤ} (h : (x, y) ∈ S) {X Y : ℝ} (u v : ℝ)
    (hu : u = 0 ∨ u = 1) (hv : v = 0 ∨ v = 1) (hX : X = x + u) (hY : Y = y + v) :
    (X, Y) ∈ region S := by
  rw [hX, hY]; exact corner_mem h u v hu hv

variable {y0 K a b}

lemma lo_le (i : ℕ) : lo a i ≤ a i := by
  unfold lo; split_ifs with h
  · rw [h]
  · exact min_le_right _ _

lemma le_hi (i : ℕ) : b i + 1 ≤ hi b i := by
  unfold hi; split_ifs with h
  · rw [h]
  · simp

lemma lo'_le (i : ℕ) : lo' K a i ≤ a i := by
  unfold lo'; split_ifs
  · exact le_rfl
  · exact min_le_left _ _

lemma le_hi' (i : ℕ) : b i + 1 ≤ hi' K b i := by
  unfold hi'; split_ifs
  · exact le_rfl
  · simp

lemma cast_pred (y0 : ℤ) {i : ℕ} (h : i ≠ 0) :
    ((y0 + ((i - 1 : ℕ) : ℤ) : ℤ) : ℝ) + 1 = (y0 : ℝ) + i := by
  have : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  push_cast; rw [this]; ring

lemma bl_mem (S : Finset (ℤ × ℤ)) (ha : ∀ i ≤ K, (a i, y0 + i) ∈ S) {i : ℕ} (hiK : i ≤ K) : ((lo a i : ℝ), (y0 : ℝ) + i) ∈ region S := by
  unfold lo
  split_ifs with h0
  · subst h0; exact pt_mem (ha 0 (by omega)) 0 0 (by simp) (by simp) (by simp) (by simp)
  · rcases le_total (a (i - 1)) (a i) with h | h
    · rw [min_eq_left h]
      exact pt_mem (ha (i - 1) (by omega)) 0 1 (by simp) (by simp) (by simp)
        (cast_pred y0 h0).symm
    · rw [min_eq_right h]
      exact pt_mem (ha i hiK) 0 0 (by simp) (by simp) (by simp) (by push_cast; ring)

lemma br_mem (S : Finset (ℤ × ℤ)) (hb : ∀ i ≤ K, (b i, y0 + i) ∈ S) {i : ℕ} (hiK : i ≤ K) : ((hi b i : ℝ), (y0 : ℝ) + i) ∈ region S := by
  unfold hi
  split_ifs with h0
  · subst h0
    exact pt_mem (hb 0 (by omega)) 1 0 (by simp) (by simp) (by push_cast; ring) (by simp)
  · rcases le_total (b (i - 1)) (b i) with h | h
    · rw [max_eq_right h]
      exact pt_mem (hb i hiK) 1 0 (by simp) (by simp) (by push_cast; ring) (by push_cast; ring)
    · rw [max_eq_left h]
      exact pt_mem (hb (i - 1) (by omega)) 1 1 (by simp) (by simp) (by push_cast; ring)
        (cast_pred y0 h0).symm

lemma tl_mem (S : Finset (ℤ × ℤ)) (ha : ∀ i ≤ K, (a i, y0 + i) ∈ S) {i : ℕ} (hiK : i ≤ K) : ((lo' K a i : ℝ), (y0 : ℝ) + i + 1) ∈ region S := by
  unfold lo'
  split_ifs with hK
  · exact pt_mem (ha i hiK) 0 1 (by simp) (by simp) (by simp) (by push_cast; ring)
  · rcases le_total (a i) (a (i + 1)) with h | h
    · rw [min_eq_left h]
      exact pt_mem (ha i hiK) 0 1 (by simp) (by simp) (by simp) (by push_cast; ring)
    · rw [min_eq_right h]
      exact pt_mem (ha (i + 1) (by omega)) 0 0 (by simp) (by simp) (by simp) (by push_cast; ring)

lemma tr_mem (S : Finset (ℤ × ℤ)) (hb : ∀ i ≤ K, (b i, y0 + i) ∈ S) {i : ℕ} (hiK : i ≤ K) : ((hi' K b i : ℝ), (y0 : ℝ) + i + 1) ∈ region S := by
  unfold hi'
  split_ifs with hK
  · exact pt_mem (hb i hiK) 1 1 (by simp) (by simp) (by push_cast; ring) (by push_cast; ring)
  · rcases le_total (b i) (b (i + 1)) with h | h
    · rw [max_eq_right h]
      exact pt_mem (hb (i + 1) (by omega)) 1 0 (by simp) (by simp) (by push_cast; ring)
        (by push_cast; ring)
    · rw [max_eq_left h]
      exact pt_mem (hb i hiK) 1 1 (by simp) (by simp) (by push_cast; ring) (by push_cast; ring)

/-- **The strip bound.** -/
theorem strip_bound (S : Finset (ℤ × ℤ)) (ha : ∀ i ≤ K, (a i, y0 + i) ∈ S)
    (hb : ∀ i ≤ K, (b i, y0 + i) ∈ S) (hab : ∀ i ≤ K, a i ≤ b i) :
    ENNReal.ofReal (((∑ i ∈ Finset.range (K + 1),
        ((hi b i - lo a i) + (hi' K b i - lo' K a i)) : ℤ) : ℝ) / 2)
      ≤ volume (convexHull ℝ (region S)) := by
  set Kh := convexHull ℝ (region S)
  have hKc : Convex ℝ Kh := convex_convexHull ℝ _
  have hsub : region S ⊆ Kh := subset_convexHull ℝ _
  set y : ℕ → ℝ := fun i => (y0 : ℝ) + i
  set P1 : ℕ → ℝ × ℝ := fun i => ((lo a i : ℝ), y i)
  set P2 : ℕ → ℝ × ℝ := fun i => ((hi b i : ℝ), y i)
  set P3 : ℕ → ℝ × ℝ := fun i => ((hi' K b i : ℝ), y i + 1)
  set P4 : ℕ → ℝ × ℝ := fun i => ((lo' K a i : ℝ), y i + 1)
  set T1 : ℕ → Set (ℝ × ℝ) := fun i => tri (P1 i) (P2 i) (P3 i)
  set T2 : ℕ → Set (ℝ × ℝ) := fun i => tri (P1 i) (P3 i) (P4 i)
  have hloh : ∀ i ≤ K, (lo a i : ℝ) ≤ hi b i := fun i hiK => by
    have := lo_le (a := a) i; have := le_hi (b := b) i; have := hab i hiK
    exact_mod_cast (show lo a i ≤ hi b i by omega)
  have hloh' : ∀ i ≤ K, (lo' K a i : ℝ) ≤ hi' K b i := fun i hiK => by
    have := lo'_le (K := K) (a := a) i; have := le_hi' (K := K) (b := b) i; have := hab i hiK
    exact_mod_cast (show lo' K a i ≤ hi' K b i by omega)
  have hT1 : ∀ i ≤ K, T1 i ⊆ Kh := fun i hiK =>
    tri_subset hKc (hsub (bl_mem S ha hiK)) (hsub (br_mem S hb hiK)) (hsub (tr_mem S hb hiK))
  have hT2 : ∀ i ≤ K, T2 i ⊆ Kh := fun i hiK =>
    tri_subset hKc (hsub (bl_mem S ha hiK)) (hsub (tr_mem S hb hiK)) (hsub (tl_mem S ha hiK))
  have hv1 : ∀ i ≤ K, volume (T1 i) = ENNReal.ofReal (((hi b i : ℝ) - lo a i) / 2) := by
    intro i hiK
    rw [volume_tri]; congr 2
    simp only [P1, P2, P3, det2, Prod.fst_sub, Prod.snd_sub]
    rw [abs_of_nonneg] <;> nlinarith [hloh i hiK]
  have hv2 : ∀ i ≤ K, volume (T2 i) = ENNReal.ofReal (((hi' K b i : ℝ) - lo' K a i) / 2) := by
    intro i hiK
    rw [volume_tri]; congr 2
    simp only [P1, P3, P4, det2, Prod.fst_sub, Prod.snd_sub]
    rw [abs_of_nonneg] <;> nlinarith [hloh' i hiK]
  -- the two triangles of a strip
  have h12 : ∀ i ≤ K, volume (T1 i ∩ T2 i) = 0 := by
    intro i hiK
    refine volume_inter_halfplanes (a := -1) (b := (hi' K b i : ℝ) - lo a i)
      (c := -(lo a i : ℝ) + ((hi' K b i : ℝ) - lo a i) * y i) (Or.inl (by norm_num)) ?_ ?_
    · refine tri_halfplane_le ?_ ?_ ?_ <;> simp only [P1, P2, P3] <;> nlinarith [hloh i hiK]
    · refine tri_halfplane_ge ?_ ?_ ?_ <;> simp only [P1, P3, P4] <;> nlinarith [hloh' i hiK]
  have hstrip : ∀ i ≤ K, volume (T1 i ∪ T2 i) = volume (T1 i) + volume (T2 i) := fun i hiK =>
    measure_union₀ (measurableSet_tri _ _ _).nullMeasurableSet (h12 i hiK)
  have hlow : ∀ i ≤ K, ∀ p ∈ T1 i ∪ T2 i, y i ≤ p.2 := by
    intro i hiK p hp
    rcases hp with hp | hp
    · have := tri_halfplane_ge (α := 0) (β := 1) (γ := y i) (a := P1 i) (b := P2 i) (c := P3 i)
        (by simp [P1]) (by simp [P2]) (by simp [P3]) p hp
      simpa using this
    · have := tri_halfplane_ge (α := 0) (β := 1) (γ := y i) (a := P1 i) (b := P3 i) (c := P4 i)
        (by simp [P1]) (by simp [P3]) (by simp [P4]) p hp
      simpa using this
  have hupp : ∀ i ≤ K, ∀ p ∈ T1 i ∪ T2 i, p.2 ≤ y i + 1 := by
    intro i hiK p hp
    rcases hp with hp | hp
    · have := tri_halfplane_le (α := 0) (β := 1) (γ := y i + 1) (a := P1 i) (b := P2 i)
        (c := P3 i) (by simp [P1]) (by simp [P2]) (by simp [P3]) p hp
      simpa using this
    · have := tri_halfplane_le (α := 0) (β := 1) (γ := y i + 1) (a := P1 i) (b := P3 i)
        (c := P4 i) (by simp [P1]) (by simp [P3]) (by simp [P4]) p hp
      simpa using this
  have hU := measure_biUnion_finset₀ (μ := volume) (s := Finset.range (K + 1))
    (f := fun i => T1 i ∪ T2 i) (by
      intro i hiK j hj hij
      simp only [Finset.coe_range, mem_Iio] at hiK hj
      show volume ((T1 i ∪ T2 i) ∩ (T1 j ∪ T2 j)) = 0
      rcases lt_or_gt_of_ne hij with h | h
      · refine volume_inter_halfplanes (a := 0) (b := 1) (c := y i + 1) (Or.inr one_ne_zero)
          (fun p hp => by simpa using hupp i (by omega) p hp) (fun p hp => ?_)
        have := hlow j (by omega) p hp
        have : y i + 1 ≤ y j := by
          simp only [y]; have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
          linarith
        simp; linarith
      · refine volume_inter_halfplanes (a := 0) (b := -1) (c := -(y j + 1)) (Or.inr (by norm_num))
          (fun p hp => ?_) (fun p hp => by simpa using hupp j (by omega) p hp)
        have := hlow i (by omega) p hp
        have : y j + 1 ≤ y i := by
          simp only [y]; have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
          linarith
        simp; linarith)
    (fun i _ => ((measurableSet_tri _ _ _).union (measurableSet_tri _ _ _)).nullMeasurableSet)
  have hUsub : (⋃ i ∈ Finset.range (K + 1), (T1 i ∪ T2 i)) ⊆ Kh := by
    refine iUnion₂_subset fun i hiK => union_subset (hT1 i ?_) (hT2 i ?_) <;>
      simp at hiK <;> omega
  refine le_trans (le_of_eq ?_) ((le_of_eq hU.symm).trans (measure_mono hUsub))
  push_cast
  rw [Finset.sum_div, ENNReal.ofReal_sum_of_nonneg (fun i hiK => by
    simp at hiK; have := hloh i (by omega); have := hloh' i (by omega); linarith)]
  refine Finset.sum_congr rfl fun i hiK => ?_
  simp at hiK
  rw [hstrip i (by omega), hv1 i (by omega), hv2 i (by omega),
    ← ENNReal.ofReal_add (by linarith [hloh i (by omega)]) (by linarith [hloh' i (by omega)])]
  congr 1; ring

end Strip

/-! ### A triangle outside the polyomino -/

/-- A triangle inside one column of cells that misses the cells of `S` in that column. -/
lemma tri_null (S : Finset (ℤ × ℤ)) (X Y : ℤ) {T : Set (ℝ × ℝ)}
    (hx : ∀ p ∈ T, (X : ℝ) ≤ p.1 ∧ p.1 ≤ X + 1)
    (hcol : ((∀ p ∈ T, (Y : ℝ) ≤ p.2) ∧ ∀ y, (X, y) ∈ S → y + 1 ≤ Y) ∨
      ((∀ p ∈ T, p.2 ≤ (Y : ℝ)) ∧ ∀ y, (X, y) ∈ S → Y ≤ y)) :
    ∀ c ∈ S, volume (T ∩ cell c) = 0 := by
  rintro ⟨x, y⟩ hc
  rcases lt_trichotomy x X with h | rfl | h
  · refine volume_inter_halfplanes (a := -1) (b := 0) (c := -(X : ℝ)) (Or.inl (by norm_num))
      (fun p hp => by have := (hx p hp).1; simp; linarith) (fun p hp => ?_)
    have h1 := hp.1.2
    have : (x : ℝ) + 1 ≤ X := by exact_mod_cast h
    simp; linarith
  · rcases hcol with ⟨hT, hS⟩ | ⟨hT, hS⟩
    · have hy := hS y hc
      refine volume_inter_halfplanes (a := 0) (b := -1) (c := -(Y : ℝ)) (Or.inr (by norm_num))
        (fun p hp => by have := hT p hp; simp; linarith) (fun p hp => ?_)
      have h1 := hp.2.2
      have : (y : ℝ) + 1 ≤ Y := by exact_mod_cast hy
      simp; linarith
    · have hy := hS y hc
      refine volume_inter_halfplanes (a := 0) (b := 1) (c := (Y : ℝ)) (Or.inr (by norm_num))
        (fun p hp => by have := hT p hp; simp; linarith) (fun p hp => ?_)
      have h1 := hp.2.1
      have : (Y : ℝ) ≤ y := by exact_mod_cast hy
      simp; linarith
  · refine volume_inter_halfplanes (a := 1) (b := 0) (c := (X : ℝ) + 1) (Or.inl (by norm_num))
      (fun p hp => by have := (hx p hp).2; simp; linarith) (fun p hp => ?_)
    have h1 := hp.1.1
    have : (X : ℝ) + 1 ≤ x := by exact_mod_cast h
    simp; linarith

/-- A set in the hull that misses the cells adds its area to `n`. -/
lemma add_le_hull (S : Finset (ℤ × ℤ)) {T : Set (ℝ × ℝ)} (hTm : MeasurableSet T)
    (hT : T ⊆ convexHull ℝ (region S)) (hnull : ∀ c ∈ S, volume (T ∩ cell c) = 0) :
    (S.card : ENNReal) + volume T ≤ volume (convexHull ℝ (region S)) := by
  have hdisj : volume (region S ∩ T) = 0 := by
    rw [region, iUnion₂_inter]
    exact (measure_biUnion_null_iff (Finset.countable_toSet S)).mpr fun c hc => by
      rw [inter_comm]; exact hnull c hc
  rw [← volume_region, ← measure_union₀ hTm.nullMeasurableSet hdisj]
  exact measure_mono (union_subset (subset_convexHull ℝ _) hT)

/-- Coordinates of the points of a triangle lie between the extreme coordinates of its
vertices. -/
lemma tri_bounds {P Q R : ℝ × ℝ} {lo hi : ℝ} (f : ℝ × ℝ → ℝ) (α β : ℝ)
    (hf : ∀ p, f p = α * p.1 + β * p.2)
    (h1 : lo ≤ f P ∧ f P ≤ hi) (h2 : lo ≤ f Q ∧ f Q ≤ hi) (h3 : lo ≤ f R ∧ f R ≤ hi) :
    ∀ p ∈ tri P Q R, lo ≤ f p ∧ f p ≤ hi := by
  intro p hp
  simp only [hf] at h1 h2 h3 ⊢
  exact ⟨tri_halfplane_ge h1.1 h2.1 h3.1 p hp, tri_halfplane_le h1.2 h2.2 h3.2 p hp⟩

/-! ### Sequences with total variation at most one -/

lemma const_of_steps (f : ℕ → ℤ) (j K : ℕ) (h : ∀ i, j ≤ i → i < K → f (i + 1) = f i) :
    ∀ i, j ≤ i → i ≤ K → f i = f j := by
  intro i hji hiK
  induction i with
  | zero => have : j = 0 := by omega
            rw [this]
  | succ i ih =>
    rcases Nat.eq_or_lt_of_le hji with h' | h'
    · rw [h']
    · rw [h i (by omega) (by omega), ih (by omega) (by omega)]

lemma var_le_one (D : ℕ → ℤ) (K : ℕ) (h0 : ∀ i, 0 ≤ D i)
    (h : ∑ i ∈ Finset.range K, D i ≤ 1) :
    (∀ i < K, D i = 0) ∨ ∃ j < K, D j = 1 ∧ ∀ i < K, i ≠ j → D i = 0 := by
  by_cases hall : ∀ i < K, D i = 0
  · exact Or.inl hall
  · push Not at hall
    obtain ⟨j, hj, hDj⟩ := hall
    have hsplit := Finset.add_sum_erase (Finset.range K) D (Finset.mem_range.mpr hj)
    have hrest : 0 ≤ ∑ i ∈ (Finset.range K).erase j, D i := Finset.sum_nonneg fun i _ => h0 i
    have hDj1 : D j = 1 := by have := h0 j; omega
    refine Or.inr ⟨j, hj, hDj1, fun i hi hij => ?_⟩
    have hz : ∑ i ∈ (Finset.range K).erase j, D i = 0 := by omega
    exact (Finset.sum_eq_zero_iff_of_nonneg fun i _ => h0 i).mp hz i
      (Finset.mem_erase.mpr ⟨hij, Finset.mem_range.mpr hi⟩)

/-- A lattice triangle in one column of the hull, outside the polyomino, has `|det| ≤ 1` when the
hull area is `n + 1/2`. -/
lemma tri_case (S : Finset (ℤ × ℤ)) (X Y : ℤ) (P Q R : ℝ × ℝ) (hP : P ∈ region S)
    (hQ : Q ∈ region S) (hR : R ∈ region S)
    (hx : ∀ p ∈ ({P, Q, R} : Set (ℝ × ℝ)), (X : ℝ) ≤ p.1 ∧ p.1 ≤ X + 1)
    (hcol : ((∀ p ∈ ({P, Q, R} : Set (ℝ × ℝ)), (Y : ℝ) ≤ p.2) ∧ ∀ y, (X, y) ∈ S → y + 1 ≤ Y) ∨
      ((∀ p ∈ ({P, Q, R} : Set (ℝ × ℝ)), p.2 ≤ (Y : ℝ)) ∧ ∀ y, (X, y) ∈ S → Y ≤ y))
    (hv : volume (convexHull ℝ (region S)) = ENNReal.ofReal ((S.card : ℝ) + 1 / 2)) :
    |det2 (Q - P) (R - P)| ≤ 1 := by
  have hsub := subset_convexHull ℝ (region S)
  have hT : tri P Q R ⊆ convexHull ℝ (region S) :=
    tri_subset (convex_convexHull ℝ _) (hsub hP) (hsub hQ) (hsub hR)
  have hxT := tri_bounds (P := P) (Q := Q) (R := R) (lo := X) (hi := X + 1) (fun p => p.1) 1 0
    (fun p => by ring) (hx P (by simp)) (hx Q (by simp)) (hx R (by simp))
  have hnull : ∀ c ∈ S, volume (tri P Q R ∩ cell c) = 0 := by
    refine tri_null S X Y (fun p hp => hxT p hp) ?_
    rcases hcol with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine Or.inl ⟨fun p hp => ?_, h2⟩
      exact tri_halfplane_ge (α := 0) (β := 1) (by simpa using h1 P (by simp))
        (by simpa using h1 Q (by simp)) (by simpa using h1 R (by simp)) p hp |>.trans_eq' (by ring)
        |> fun h => by simpa using h
    · refine Or.inr ⟨fun p hp => ?_, h2⟩
      have := tri_halfplane_le (α := 0) (β := 1) (γ := (Y : ℝ)) (by simpa using h1 P (by simp))
        (by simpa using h1 Q (by simp)) (by simpa using h1 R (by simp)) p hp
      simpa using this
  have := add_le_hull S (measurableSet_tri P Q R) hT hnull
  rw [hv, volume_tri, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_add (by positivity)
    (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at this
  linarith

/-! ### The theorem -/

/-- **Item 26, the case `m = 1`.** A polyomino with `n` cells and hull area `n + 1/2` has `n + 1`
equal to a product of two integers at least `2`. -/
theorem m_one_composite (S : Finset (ℤ × ℤ)) (hS : IsPolyomino S)
    (hv : volume (convexHull ℝ (region S)) = ENNReal.ofReal ((S.card : ℝ) + 1 / 2)) :
    ∃ p q : ℕ, 2 ≤ p ∧ 2 ≤ q ∧ S.card + 1 = p * q := by
  obtain ⟨c0, hc0, hmin⟩ := S.exists_min_image Prod.snd hS.1
  obtain ⟨c1, hc1, hmax⟩ := S.exists_max_image Prod.snd hS.1
  set y0 := c0.2 with hy0
  set K := (c1.2 - y0).toNat with hKdef
  have hy0c1 := hmin c1 hc1
  have hK : y0 + (K : ℤ) = c1.2 := by omega
  have hne : ∀ i ≤ K, (rowF S (y0 + i)).Nonempty := fun i hi =>
    row_nonempty hS hc0 hc1 (by omega) (by omega)
  set a : ℕ → ℤ := fun i => if h : i ≤ K then (rowF S (y0 + i)).min' (hne i h) else 0 with hadef
  set b : ℕ → ℤ := fun i => if h : i ≤ K then (rowF S (y0 + i)).max' (hne i h) else 0 with hbdef
  have ha : ∀ i ≤ K, (a i, y0 + i) ∈ S := fun i hi => by
    simp only [a, hi, ↓reduceDIte]; exact mem_rowF.mp (Finset.min'_mem _ _)
  have hb : ∀ i ≤ K, (b i, y0 + i) ∈ S := fun i hi => by
    simp only [b, hi, ↓reduceDIte]; exact mem_rowF.mp (Finset.max'_mem _ _)
  have hrowsub : ∀ i ≤ K, rowF S (y0 + i) ⊆ Finset.Icc (a i) (b i) := fun i hi x hx => by
    simp only [a, b, hi, ↓reduceDIte, Finset.mem_Icc]
    exact ⟨Finset.min'_le _ _ hx, Finset.le_max' _ _ hx⟩
  have hab : ∀ i ≤ K, a i ≤ b i := fun i hi =>
    (Finset.mem_Icc.mp (hrowsub i hi (mem_rowF.mpr (ha i hi)))).2
  have hspan : ∀ i ≤ K, ((rowF S (y0 + i)).card : ℤ) ≤ b i - a i + 1 := fun i hi => by
    have := Finset.card_le_card (hrowsub i hi)
    rw [Int.card_Icc] at this
    have h2 := hab i hi
    omega
  -- every cell lies in one of the rows
  have hrows : ∀ c ∈ S, y0 ≤ c.2 ∧ c.2 ≤ y0 + K := fun c hc =>
    ⟨hmin c hc, by rw [hK]; exact hmax c hc⟩
  -- the number of cells is the sum of the row lengths
  have hcard : (S.card : ℤ) = ∑ i ∈ Finset.range (K + 1), ((rowF S (y0 + i)).card : ℤ) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun c => (c.2 - y0).toNat)
      (t := Finset.range (K + 1)) (fun c hc => by
        have := hrows c hc; simp only [Finset.coe_range, mem_Iio]; omega)]
    push_cast
    refine Finset.sum_congr rfl fun i hi => ?_
    have hfib : S.filter (fun c => (c.2 - y0).toNat = i) = S.filter (fun c => c.2 = y0 + i) := by
      refine Finset.filter_congr fun c hc => ?_
      have := hrows c hc; omega
    rw [hfib, rowF, Finset.card_image_of_injOn]
    intro c hc d hd hcd
    simp only [Finset.coe_filter, mem_ofPred_eq] at hc hd
    exact Prod.ext hcd (hc.2.trans hd.2.symm)
  -- the strip bound
  have hst := strip_bound (y0 := y0) (K := K) S ha hb hab
  rw [sum_excess, hv, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hst
  set D : ℕ → ℤ := fun i => |a (i + 1) - a i| + |b (i + 1) - b i| with hD
  have hD0 : ∀ i, 0 ≤ D i := fun i => by positivity
  have hint : ∑ i ∈ Finset.range (K + 1), 2 * (b i - a i + 1) + ∑ i ∈ Finset.range K, D i
      ≤ 2 * (S.card : ℤ) + 1 := by
    have : ((∑ i ∈ Finset.range (K + 1), 2 * (b i - a i + 1) + ∑ i ∈ Finset.range K, D i : ℤ) : ℝ)
        ≤ 2 * (S.card : ℝ) + 1 := by linarith
    exact_mod_cast this
  rw [hcard] at hint
  set g : ℕ → ℤ := fun i => (b i - a i + 1) - ((rowF S (y0 + i)).card : ℤ)
  have hg0 : ∀ i ∈ Finset.range (K + 1), 0 ≤ g i := fun i hi => by
    have := hspan i (by simp at hi; omega); simp only [g]; omega
  have hgsum : 2 * ∑ i ∈ Finset.range (K + 1), g i + ∑ i ∈ Finset.range K, D i ≤ 1 := by
    have : ∑ i ∈ Finset.range (K + 1), 2 * (b i - a i + 1)
        = 2 * ∑ i ∈ Finset.range (K + 1), g i
          + 2 * ∑ i ∈ Finset.range (K + 1), ((rowF S (y0 + i)).card : ℤ) := by
      rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp only [g]; ring
    linarith
  have hDsum : ∑ i ∈ Finset.range K, D i ≤ 1 := by
    have := Finset.sum_nonneg hg0; linarith
  have hgz : ∀ i ≤ K, g i = 0 := by
    intro i hi
    have hsum0 : ∑ i ∈ Finset.range (K + 1), g i = 0 := by
      have := Finset.sum_nonneg hg0
      have := Finset.sum_nonneg (s := Finset.range K) fun i _ => hD0 i
      omega
    exact (Finset.sum_eq_zero_iff_of_nonneg hg0).mp hsum0 i (by simp; omega)
  -- rows are intervals
  have hmemS : ∀ i ≤ K, ∀ x : ℤ, (x, y0 + i) ∈ S ↔ a i ≤ x ∧ x ≤ b i := by
    intro i hi x
    have heq : rowF S (y0 + i) = Finset.Icc (a i) (b i) := by
      refine Finset.eq_of_subset_of_card_le (hrowsub i hi) ?_
      have := hgz i hi; simp only [g] at this
      rw [Int.card_Icc]; have := hab i hi; omega
    rw [← mem_rowF, heq, Finset.mem_Icc]
  have hn : (S.card : ℤ) = ∑ i ∈ Finset.range (K + 1), (b i - a i + 1) := by
    rw [hcard]; refine Finset.sum_congr rfl fun i hi => ?_
    have := hgz i (by simp at hi; omega); simp only [g] at this; linarith
  have hcellS : ∀ c ∈ S, ∃ i ≤ K, c.2 = y0 + i ∧ a i ≤ c.1 ∧ c.1 ≤ b i := by
    intro c hc
    obtain ⟨h1, h2⟩ := hrows c hc
    refine ⟨(c.2 - y0).toNat, by omega, by omega, ?_⟩
    have := (hmemS (c.2 - y0).toNat (by omega) c.1).mp (by
      have : y0 + (((c.2 - y0).toNat : ℕ) : ℤ) = c.2 := by omega
      rw [this]; exact hc)
    exact this
  rcases var_le_one D K hD0 hDsum with hall | ⟨j, hjK, hDj, hrest⟩
  · -- a rectangle
    have hca := const_of_steps a 0 K (fun i _ hi => by
      have := hall i hi; simp only [D] at this
      have h1 := abs_nonneg (a (i + 1) - a i); have h2 := abs_nonneg (b (i + 1) - b i)
      have : |a (i + 1) - a i| = 0 := by linarith
      rw [abs_eq_zero] at this; linarith)
    have hcb := const_of_steps b 0 K (fun i _ hi => by
      have := hall i hi; simp only [D] at this
      have h1 := abs_nonneg (a (i + 1) - a i); have h2 := abs_nonneg (b (i + 1) - b i)
      have : |b (i + 1) - b i| = 0 := by linarith
      rw [abs_eq_zero] at this; linarith)
    have hbox : convexHull ℝ (region S) ⊆ Icc ((a 0 : ℝ), (y0 : ℝ)) ((b 0 : ℝ) + 1, (y0 : ℝ) + K + 1) := by
      refine convexHull_min ?_ (convex_Icc _ _)
      refine iUnion₂_subset fun c hc => ?_
      obtain ⟨i, hi, hy, hx1, hx2⟩ := hcellS c hc
      rw [hca i (by omega) hi] at hx1; rw [hcb i (by omega) hi] at hx2
      intro p hp
      simp only [cell, mem_prod, mem_Icc] at hp
      have e1 : (a 0 : ℝ) ≤ c.1 := by exact_mod_cast hx1
      have e2 : (c.1 : ℝ) ≤ b 0 := by exact_mod_cast hx2
      have e3 : (c.2 : ℝ) = y0 + i := by rw [hy]; push_cast; ring
      have e4 : (i : ℝ) ≤ K := by exact_mod_cast hi
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp <;> linarith
    have hvol := measure_mono (μ := volume) hbox
    have hab0 : ((a 0 : ℤ) : ℝ) ≤ b 0 := by exact_mod_cast hab 0 (by omega)
    rw [hv, ← Icc_prod_Icc, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
      Real.volume_Icc, ← ENNReal.ofReal_mul (by linarith),
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by linarith) (by linarith))] at hvol
    have hn' : (S.card : ℤ) = (K + 1) * (b 0 - a 0 + 1) := by
      rw [hn, Finset.sum_congr rfl fun i hi => by
        rw [hca i (by omega) (by simp at hi; omega), hcb i (by omega) (by simp at hi; omega)]]
      simp
    have : (S.card : ℝ) = ((K : ℝ) + 1) * ((b 0 : ℝ) - a 0 + 1) := by exact_mod_cast hn'
    exfalso; nlinarith
  · -- one step between a lower and an upper block of rows
    have hz : ∀ i < K, i ≠ j → a (i + 1) = a i ∧ b (i + 1) = b i := fun i hi hij => by
      have := hrest i hi hij; simp only [D] at this
      have h1 := abs_nonneg (a (i + 1) - a i); have h2 := abs_nonneg (b (i + 1) - b i)
      constructor
      · have : |a (i + 1) - a i| = 0 := by linarith
        rw [abs_eq_zero] at this; linarith
      · have : |b (i + 1) - b i| = 0 := by linarith
        rw [abs_eq_zero] at this; linarith
    have hstep : ∀ f : ℕ → ℤ, (∀ i < K, i ≠ j → f (i + 1) = f i) →
        (∀ i ≤ j, f i = f 0) ∧ ∀ i, j + 1 ≤ i → i ≤ K → f i = f (j + 1) := fun f hf =>
      ⟨fun i hi => const_of_steps f 0 j (fun k _ hk => hf k (by omega) (by omega)) i (by omega) hi,
        fun i h1 h2 => const_of_steps f (j + 1) K (fun k hk hk' => hf k hk' (by omega)) i h1 h2⟩
    obtain ⟨ha1, ha2⟩ := hstep a fun i hi hij => (hz i hi hij).1
    obtain ⟨hb1, hb2⟩ := hstep b fun i hi hij => (hz i hi hij).2
    have hnsplit : (S.card : ℤ) = ((j : ℤ) + 1) * (b 0 - a 0 + 1)
        + ((K : ℤ) - j) * (b (j + 1) - a (j + 1) + 1) := by
      have e1 : ∑ i ∈ Finset.range (j + 1), (b i - a i + 1)
          = ∑ i ∈ Finset.range (j + 1), (b 0 - a 0 + 1) :=
        Finset.sum_congr rfl fun i hi => by
          rw [Finset.mem_range] at hi; rw [ha1 i (by omega), hb1 i (by omega)]
      have e2 : ∑ i ∈ Finset.Ico (j + 1) (K + 1), (b i - a i + 1)
          = ∑ i ∈ Finset.Ico (j + 1) (K + 1), (b (j + 1) - a (j + 1) + 1) :=
        Finset.sum_congr rfl fun i hi => by
          rw [Finset.mem_Ico] at hi; rw [ha2 i (by omega) (by omega), hb2 i (by omega) (by omega)]
      rw [hn, ← Finset.sum_range_add_sum_Ico _ (show j + 1 ≤ K + 1 by omega), e1, e2,
        Finset.sum_const, Finset.sum_const, Finset.card_range, Nat.card_Ico, nsmul_eq_mul,
        nsmul_eq_mul, Nat.cast_sub (by omega)]
      push_cast; ring
    have hA : a j = a 0 := ha1 j le_rfl
    have hB : b j = b 0 := hb1 j le_rfl
    have hab1 := hab (j + 1) (by omega)
    have hjrow : ∀ x : ℤ, (x, y0 + (j : ℤ)) ∈ S ↔ a 0 ≤ x ∧ x ≤ b 0 := fun x => by
      rw [hmemS j (by omega), hA, hB]
    have hj1row : ∀ x : ℤ, (x, y0 + ((j + 1 : ℕ) : ℤ)) ∈ S ↔ a (j + 1) ≤ x ∧ x ≤ b (j + 1) :=
      hmemS (j + 1) (by omega)
    have hKrow : ∀ x : ℤ, (x, y0 + (K : ℤ)) ∈ S ↔ a (j + 1) ≤ x ∧ x ≤ b (j + 1) := fun x => by
      rw [hmemS K le_rfl, ha2 K (by omega) le_rfl, hb2 K (by omega) le_rfl]
    have h0row : ∀ x : ℤ, (x, y0 + ((0 : ℕ) : ℤ)) ∈ S ↔ a 0 ≤ x ∧ x ≤ b 0 := hmemS 0 (by omega)
    have hcol : ∀ X y : ℤ, (X, y) ∈ S → ∃ i ≤ K, y = y0 + i ∧
        ((i ≤ j ∧ a 0 ≤ X ∧ X ≤ b 0) ∨ (j + 1 ≤ i ∧ a (j + 1) ≤ X ∧ X ≤ b (j + 1))) := by
      intro X y hXy
      obtain ⟨i, hi, hyi, h1, h2⟩ := hcellS _ hXy
      refine ⟨i, hi, hyi, ?_⟩
      rcases le_or_gt i j with h | h
      · exact Or.inl ⟨h, by rw [← ha1 i h]; exact h1, by rw [← hb1 i h]; exact h2⟩
      · exact Or.inr ⟨h, by rw [← ha2 i h hi]; exact h1, by rw [← hb2 i h hi]; exact h2⟩
    have hjKr : (j : ℝ) + 1 ≤ K := by exact_mod_cast hjK
    have hab0 := hab 0 (by omega)
    simp only [D] at hDj
    have hcases : (a (j + 1) = a 0 ∧ (b (j + 1) = b 0 - 1 ∨ b (j + 1) = b 0 + 1)) ∨
        (b (j + 1) = b 0 ∧ (a (j + 1) = a 0 + 1 ∨ a (j + 1) = a 0 - 1)) := by
      rw [hA, hB] at hDj
      rcases abs_cases (a (j + 1) - a 0) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        rcases abs_cases (b (j + 1) - b 0) with ⟨h2, _⟩ | ⟨h2, _⟩ <;> omega
    rcases hcases with ⟨hae, hbe | hbe⟩ | ⟨hbe, hae | hae⟩
    · -- the right end drops by one: column `b 0` above row `j` is empty
      have hdet := tri_case S (b 0) (y0 + j + 1) ((b 0 : ℝ), (y0 : ℝ) + j + 1)
        ((b 0 : ℝ) + 1, (y0 : ℝ) + j + 1) ((b 0 : ℝ), (y0 : ℝ) + K + 1)
        (pt_mem ((hjrow _).mpr ⟨hab 0 (by omega), le_rfl⟩) 0 1 (by simp) (by simp) (by simp)
          (by push_cast; ring))
        (pt_mem ((hjrow _).mpr ⟨hab 0 (by omega), le_rfl⟩) 1 1 (by simp) (by simp)
          (by ring) (by push_cast; ring))
        (pt_mem ((hKrow (b 0 - 1)).mpr ⟨by omega, by omega⟩) 1 1 (by simp) (by simp)
          (by push_cast; ring) (by push_cast; ring))
        (by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          rintro p (rfl | rfl | rfl) <;> constructor <;> push_cast <;> linarith)
        (Or.inl ⟨by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          rintro p (rfl | rfl | rfl) <;> push_cast <;> linarith, fun y hy => by
          obtain ⟨i, hi, hyi, h | h⟩ := hcol _ _ hy <;> omega⟩) hv
      simp only [det2, Prod.fst_sub, Prod.snd_sub] at hdet
      have hKj : (K : ℝ) ≤ j + 1 := by
        rw [abs_le] at hdet; nlinarith
      have hKj' : K = j + 1 := by
        have : K ≤ j + 1 := by exact_mod_cast hKj
        omega
      refine ⟨K + 1, (b 0 - a 0 + 1).toNat, by omega, by omega, ?_⟩
      have : ((S.card + 1 : ℕ) : ℤ) = (((K + 1) * (b 0 - a 0 + 1).toNat : ℕ) : ℤ) := by
        rw [Nat.cast_mul, Int.toNat_of_nonneg (by omega)]; push_cast; rw [hnsplit, hae, hbe, hKj']; push_cast; ring
      exact_mod_cast this
    · -- the right end grows by one: column `b 0 + 1` below row `j + 1` is empty
      have hdet := tri_case S (b 0 + 1) (y0 + j + 1) ((b 0 : ℝ) + 1, (y0 : ℝ))
        ((b 0 : ℝ) + 1, (y0 : ℝ) + j + 1) ((b 0 : ℝ) + 2, (y0 : ℝ) + j + 1)
        (pt_mem ((h0row _).mpr ⟨hab 0 (by omega), le_rfl⟩) 1 0 (by simp) (by simp) (by simp)
          (by push_cast; ring))
        (pt_mem ((hj1row (b 0 + 1)).mpr ⟨by omega, by omega⟩) 0 0 (by simp) (by simp)
          (by push_cast; ring) (by push_cast; ring))
        (pt_mem ((hj1row (b 0 + 1)).mpr ⟨by omega, by omega⟩) 1 0 (by simp) (by simp)
          (by push_cast; ring) (by push_cast; ring))
        (by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          rintro p (rfl | rfl | rfl) <;> constructor <;> push_cast <;> linarith)
        (Or.inr ⟨by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          rintro p (rfl | rfl | rfl) <;> push_cast <;> linarith, fun y hy => by
          obtain ⟨i, hi, hyi, h | h⟩ := hcol _ _ hy <;> omega⟩) hv
      simp only [det2, Prod.fst_sub, Prod.snd_sub] at hdet
      have hj0 : j = 0 := by
        have : (j : ℝ) ≤ 0 := by rw [abs_le] at hdet; nlinarith
        have : j ≤ 0 := by exact_mod_cast this
        omega
      refine ⟨K + 1, (b 0 - a 0 + 2).toNat, by omega, by omega, ?_⟩
      have : ((S.card + 1 : ℕ) : ℤ) = (((K + 1) * (b 0 - a 0 + 2).toNat : ℕ) : ℤ) := by
        rw [Nat.cast_mul, Int.toNat_of_nonneg (by omega)]; push_cast; rw [hnsplit, hae, hbe, hj0]; push_cast; ring
      exact_mod_cast this
    · -- the left end moves right by one: column `a 0` above row `j` is empty
      have hdet := tri_case S (a 0) (y0 + j + 1) ((a 0 : ℝ), (y0 : ℝ) + j + 1)
        ((a 0 : ℝ) + 1, (y0 : ℝ) + j + 1) ((a 0 : ℝ) + 1, (y0 : ℝ) + K + 1)
        (pt_mem ((hjrow _).mpr ⟨le_rfl, hab 0 (by omega)⟩) 0 1 (by simp) (by simp) (by simp)
          (by push_cast; ring))
        (pt_mem ((hjrow _).mpr ⟨le_rfl, hab 0 (by omega)⟩) 1 1 (by simp) (by simp)
          (by ring) (by push_cast; ring))
        (pt_mem ((hKrow (a 0 + 1)).mpr ⟨by omega, by omega⟩) 0 1 (by simp) (by simp)
          (by push_cast; ring) (by push_cast; ring))
        (by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          rintro p (rfl | rfl | rfl) <;> constructor <;> push_cast <;> linarith)
        (Or.inl ⟨by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          rintro p (rfl | rfl | rfl) <;> push_cast <;> linarith, fun y hy => by
          obtain ⟨i, hi, hyi, h | h⟩ := hcol _ _ hy <;> omega⟩) hv
      simp only [det2, Prod.fst_sub, Prod.snd_sub] at hdet
      have hKj : (K : ℝ) ≤ j + 1 := by
        rw [abs_le] at hdet; nlinarith
      have hKj' : K = j + 1 := by
        have : K ≤ j + 1 := by exact_mod_cast hKj
        omega
      refine ⟨K + 1, (b 0 - a 0 + 1).toNat, by omega, by omega, ?_⟩
      have : ((S.card + 1 : ℕ) : ℤ) = (((K + 1) * (b 0 - a 0 + 1).toNat : ℕ) : ℤ) := by
        rw [Nat.cast_mul, Int.toNat_of_nonneg (by omega)]; push_cast; rw [hnsplit, hae, hbe, hKj']; push_cast; ring
      exact_mod_cast this
    · -- the left end moves left by one: column `a 0 - 1` below row `j + 1` is empty
      have hdet := tri_case S (a 0 - 1) (y0 + j + 1) ((a 0 : ℝ), (y0 : ℝ))
        ((a 0 : ℝ) - 1, (y0 : ℝ) + j + 1) ((a 0 : ℝ), (y0 : ℝ) + j + 1)
        (pt_mem ((h0row _).mpr ⟨le_rfl, hab 0 (by omega)⟩) 0 0 (by simp) (by simp) (by simp)
          (by push_cast; ring))
        (pt_mem ((hj1row (a 0 - 1)).mpr ⟨by omega, by omega⟩) 0 0 (by simp) (by simp)
          (by push_cast; ring) (by push_cast; ring))
        (pt_mem ((hj1row (a 0 - 1)).mpr ⟨by omega, by omega⟩) 1 0 (by simp) (by simp)
          (by push_cast; ring) (by push_cast; ring))
        (by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          rintro p (rfl | rfl | rfl) <;> constructor <;> push_cast <;> linarith)
        (Or.inr ⟨by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          rintro p (rfl | rfl | rfl) <;> push_cast <;> linarith, fun y hy => by
          obtain ⟨i, hi, hyi, h | h⟩ := hcol _ _ hy <;> omega⟩) hv
      simp only [det2, Prod.fst_sub, Prod.snd_sub] at hdet
      have hj0 : j = 0 := by
        have : (j : ℝ) ≤ 0 := by rw [abs_le] at hdet; nlinarith
        have : j ≤ 0 := by exact_mod_cast this
        omega
      refine ⟨K + 1, (b 0 - a 0 + 2).toNat, by omega, by omega, ?_⟩
      have : ((S.card + 1 : ℕ) : ℤ) = (((K + 1) * (b 0 - a 0 + 2).toNat : ℕ) : ℤ) := by
        rw [Nat.cast_mul, Int.toNat_of_nonneg (by omega)]; push_cast; rw [hnsplit, hae, hbe, hj0]; push_cast; ring
      exact_mod_cast this

/-- **Item 26, Theorem 3 of Part I.** For `n ≥ 1` some polyomino with `n` cells has hull area
`n + m/2` exactly when `m ≤ ⌊(n − 1)/2⌋ ⌊n/2⌋`, and `m ≠ 1` or `n + 1` is composite. -/
theorem planar_areas (n m : ℕ) (hn : 1 ≤ n) :
    (∃ S : Finset (ℤ × ℤ), IsPolyomino S ∧ S.card = n ∧
      volume (convexHull ℝ (region S)) = ENNReal.ofReal ((n : ℝ) + (m : ℝ) / 2)) ↔
      m ≤ (n - 1) / 2 * (n / 2) ∧ (m = 1 → ¬ (n + 1).Prime) := by
  constructor
  · rintro ⟨S, hS, rfl, hv⟩
    obtain ⟨m', hm', hv'⟩ := polyomino_area_form S hS
    have hmm : m = m' := by
      rw [hv'] at hv
      have := (ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)).mp hv
      have : (m : ℝ) = m' := by linarith
      exact_mod_cast this
    subst hmm
    refine ⟨hm', fun h1 hp => ?_⟩
    subst h1
    obtain ⟨p, q, hp2, hq2, hpq⟩ := m_one_composite S hS (by rw [hv]; norm_num)
    rw [hpq] at hp
    exact Nat.not_prime_mul (by omega) (by omega) hp
  · rintro ⟨hm, h1⟩
    exact areas_attained n m hn hm h1

end DiscreteGeometry.Item26
