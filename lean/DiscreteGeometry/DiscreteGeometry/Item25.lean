import DiscreteGeometry.Item25Comb
import DiscreteGeometry.Item39
import DiscreteGeometry.Plane.Fan
import DiscreteGeometry.Polyhex.HexArea
import DiscreteGeometry.Polyhex.Bridge

/-!
# Item 25. Source's lower bounds for the hull area of a polyhex

Source (Part II, Section II.10, Theorem A, and Section II.12) proves for every polyhex `P` with `n`
cells and `p` boundary edges

* `area conv P ≥ n + (p − 6)/12` (the perimeter bound of II.12), and
* `6 (area conv P − n) ≥ L(Q̂) ≥ λ(n) = ⌈√(12n − 3)⌉ − 3` (Theorem A), where `L(Q̂)` is the
  lattice perimeter of the hexagonal hull of the centres.

Areas are in units of one cell. This file proves both inequalities. The equality cases (lattice
hexagons) are not formalised. The route is the one of II.12: every reflex vertex of the boundary
of `P` lies on a cell `H ∉ P`, and the hull contains a piece of `H` of area at least `1/6` per
reflex vertex (`cell_inter_ge`). So `area conv P ≥ n + R/6` with `R` the number of reflex vertices
(`hull_ge_reflex`). The combinatorial file `Item25Comb.lean` gives `R ≥ L(Q̂)`, `2R ≥ p − 6` and
`12n − 3 ≤ (L(Q̂) + 3)²`.

Main statements, in the axial model of `Polyhex` (cell area one):

* `perimeter_bound`: `area conv P ≥ n + (p − 6)/12`.
* `theoremA_width`: `area conv P ≥ n + L(Q̂)/6`.
* `theoremA`: `area conv P ≥ n + λ(n)/6`, with `λ(n) = lam n` from item 39, and
  `lam_spec : lam n + 3 = ⌈√(12n − 3)⌉`.
* `HexagonBounds.theoremA'`: the same for regular hexagons in Euclidean coordinates, where the
  area of a cell is `√3/2`.
-/

namespace DiscreteGeometry.Item25

open Polyhex MeasureTheory Set
open scoped Pointwise

/-! ### Cells meet in measure zero -/

/-- The hexagon lies in the three slabs `|x + 2y| ≤ 1`, `|x − y| ≤ 1`, `|2x + y| ≤ 1`. -/
lemma hexagon_subset_slabs :
    hexagon ⊆ {p : ℝ × ℝ | |p.1 + 2 * p.2| ≤ 1 ∧ |p.1 - p.2| ≤ 1 ∧ |2 * p.1 + p.2| ≤ 1} := by
  apply convexHull_min
  · intro p hp
    simp only [hexVertices, mem_insert_iff, mem_singleton_iff] at hp
    rcases hp with h | h | h | h | h | h <;> subst h <;> simp only [mem_ofPred_eq] <;>
      norm_num [abs_le]
  · intro x hx y hy a b ha hb hab
    simp only [mem_ofPred_eq, abs_le, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] at hx hy ⊢
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩⟩ := hx
    obtain ⟨⟨k1, k2⟩, ⟨k3, k4⟩, ⟨k5, k6⟩⟩ := hy
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith [mul_le_mul_of_nonneg_left h1 ha]

/-- The cell with centre `c`. -/
noncomputable def cell (c : Cell) : Set (ℝ × ℝ) := toPlane c +ᵥ hexagon

lemma mem_cell {c : Cell} {x : ℝ × ℝ} (hx : x ∈ cell c) :
    |(x.1 - c.1) + 2 * (x.2 - c.2)| ≤ 1 ∧ |(x.1 - c.1) - (x.2 - c.2)| ≤ 1 ∧
      |2 * (x.1 - c.1) + (x.2 - c.2)| ≤ 1 := by
  obtain ⟨h, hh, rfl⟩ := hx
  have := hexagon_subset_slabs hh
  simp only [vadd_eq_add, Prod.fst_add, Prod.snd_add, toPlane_fst, toPlane_snd, add_sub_cancel_left]
  exact this

lemma volume_cell (c : Cell) : volume (cell c) = 1 := by
  rw [cell, measure_vadd, volume_hexagon]

lemma isCompact_hexagon : IsCompact hexagon :=
  Set.Finite.isCompact_convexHull (𝕜 := ℝ) (by unfold hexVertices; exact toFinite _)

lemma isCompact_cell (c : Cell) : IsCompact (cell c) := isCompact_hexagon.vadd _

lemma volume_cell_inter {c d : Cell} (h : c ≠ d) : volume (cell c ∩ cell d) = 0 := by
  have key : ∀ (α β : ℝ) (hβ : β ≠ 0),
      (∀ x ∈ cell c ∩ cell d, α * x.1 + β * x.2 = α * c.1 + β * c.2 + 1 ∨
        α * x.1 + β * x.2 = α * c.1 + β * c.2 - 1) → volume (cell c ∩ cell d) = 0 := by
    intro α β hβ hx
    refine measure_mono_null (fun x hx' => ?_) (measure_union_null
      (volume_line (a := α) (c := α * c.1 + β * c.2 + 1) hβ)
      (volume_line (a := α) (c := α * c.1 + β * c.2 - 1) hβ))
    exact hx x hx'
  have hne : (d.1 - c.1, d.2 - c.2) ≠ (0, 0) := by
    intro e; apply h; simp only [Prod.mk.injEq] at e; ext <;> omega
  have : 2 ≤ |(d.1 - c.1) + 2 * (d.2 - c.2)| ∨ 2 ≤ |(d.1 - c.1) - (d.2 - c.2)| ∨
      2 ≤ |2 * (d.1 - c.1) + (d.2 - c.2)| := by
    by_contra hc
    push Not at hc
    apply hne
    simp only [abs_lt] at hc
    simp only [Prod.mk.injEq]; omega
  rcases this with h1 | h1 | h1
  · refine key 1 2 (by norm_num) fun x ⟨hxc, hxd⟩ => ?_
    have a := (mem_cell hxc).1; have b := (mem_cell hxd).1
    have h1' : (2 : ℝ) ≤ |((d.1 : ℝ) - c.1) + 2 * (d.2 - c.2)| := by exact_mod_cast h1
    rw [abs_le] at a b
    rcases le_abs'.mp h1' with h2 | h2
    · right; linarith
    · left; linarith
  · refine key 1 (-1) (by norm_num) fun x ⟨hxc, hxd⟩ => ?_
    have a := (mem_cell hxc).2.1; have b := (mem_cell hxd).2.1
    have h1' : (2 : ℝ) ≤ |((d.1 : ℝ) - c.1) - (d.2 - c.2)| := by exact_mod_cast h1
    rw [abs_le] at a b
    rcases le_abs'.mp h1' with h2 | h2
    · right; linarith
    · left; linarith
  · refine key 2 1 (by norm_num) fun x ⟨hxc, hxd⟩ => ?_
    have a := (mem_cell hxc).2.2; have b := (mem_cell hxd).2.2
    have h1' : (2 : ℝ) ≤ |2 * ((d.1 : ℝ) - c.1) + (d.2 - c.2)| := by exact_mod_cast h1
    rw [abs_le] at a b
    rcases le_abs'.mp h1' with h2 | h2
    · right; linarith
    · left; linarith

/-! ### The vertices of a cell and the fan bound -/

/-- Three times the vertices of the central cell, counterclockwise. The vertex `j` is shared with
the neighbours `nb j` and `nb (j + 1)`. -/
def W : Fin 6 → ℤ × ℤ := ![(1, 1), (-1, 2), (-2, 1), (-1, -1), (1, -2), (2, -1)]

/-- The vertices of the central cell. -/
noncomputable def wv (j : Fin 6) : ℝ × ℝ := (((W j).1 : ℝ) / 3, ((W j).2 : ℝ) / 3)

lemma wv_mem (j : Fin 6) : wv j ∈ hexagon := by
  apply subset_convexHull
  fin_cases j <;> simp [wv, W, hexVertices]

lemma nb_wv (j : Fin 6) : toPlane (nb j) + wv (j + 2) = wv j := by
  fin_cases j <;> simp [nb, wv, W, toPlane] <;> norm_num

lemma nb_wv' (j : Fin 6) : toPlane (nb (j + 1)) + wv (j + 4) = wv j := by
  fin_cases j <;> simp [nb, wv, W, toPlane] <;> norm_num

/-- Nine times `det(wv a − wv c, wv b − wv c)`. -/
def idetW (a b c : Fin 6) : ℤ :=
  ((W a).1 - (W c).1) * ((W b).2 - (W c).2) - ((W a).2 - (W c).2) * ((W b).1 - (W c).1)

lemma det_wv (a b c : Fin 6) :
    HullPlane.det2 (wv a - wv c) (wv b - wv c) = (idetW a b c : ℝ) / 9 := by
  simp only [HullPlane.det2, wv, idetW, Prod.fst_sub, Prod.snd_sub]
  push_cast; ring

lemma idetW_pos : ∀ a b c : Fin 6, c < a → a < b → 0 < idetW a b c := by decide

lemma W_inj : ∀ a b : Fin 6, W a = W b → a = b := by decide

lemma wv_inj {a b : Fin 6} (h : wv a = wv b) : a = b := by
  apply W_inj
  simp only [wv, Prod.mk.injEq] at h
  ext
  · have := h.1; field_simp at this; exact_mod_cast this
  · have := h.2; field_simp at this; exact_mod_cast this

/-- The vertices present in the hull when the neighbours in `S` are given by `b`. -/
def pres (b : Fin 6 → Bool) : List (Fin 6) := (List.finRange 6).filter fun j => b j || b (j + 1)

/-- The number of reflex vertices for the neighbour pattern `b`. -/
def rcount (b : Fin 6 → Bool) : ℕ := (List.finRange 6).countP fun j => b j && b (j + 1)

/-- Eighteen times the area of the fan over the present vertices. -/
def fanInt (b : Fin 6 → Bool) : ℤ :=
  ∑ i ∈ Finset.Ico 1 ((pres b).length - 1),
    idetW ((pres b).getD i 0) ((pres b).getD (i + 1) 0) ((pres b).getD 0 0)

/-- The finite check: for every neighbour pattern, the fan has area at least `1/6` per reflex
vertex. -/
lemma fan_check : ∀ b : Fin 6 → Bool, 3 * (rcount b : ℤ) ≤ fanInt b := by decide

lemma rf_eq (S : Finset Cell) (H : Cell) : rf S H = rcount fun j => decide (H + nb j ∈ S) := by
  unfold rf rcount
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup ((List.nodup_finRange 6).filter _)]
  congr 1
  ext j
  simp

lemma pres_sorted (b : Fin 6 → Bool) : (pres b).Pairwise (· < ·) :=
  (List.pairwise_lt_finRange 6).filter _

/-- **The fan bound.** The hull of `S` contains a piece of the cell `H` of area at least
`fanInt b / 18`, where `b` is the pattern of neighbours of `H` in `S`. -/
theorem cell_inter_fan (S : Finset Cell) (H : Cell) :
    ENNReal.ofReal ((fanInt fun j => decide (H + nb j ∈ S) : ℝ) / 18)
      ≤ volume (convexHull ℝ (region S) ∩ cell H) := by
  classical
  set b : Fin 6 → Bool := fun j => decide (H + nb j ∈ S) with hb
  by_cases h0 : fanInt b ≤ 0
  · rw [ENNReal.ofReal_of_nonpos (by
      have : (fanInt b : ℝ) ≤ 0 := by exact_mod_cast h0
      linarith)]
    exact zero_le
  set l := pres b with hl
  have hpos : 0 < fanInt b := by omega
  have hlen : 3 ≤ l.length := by
    by_contra hlt
    have : Finset.Ico 1 (l.length - 1) = ∅ := Finset.Ico_eq_empty (by omega)
    simp only [fanInt, ← hl, this, Finset.sum_empty] at hpos
    exact lt_irrefl _ hpos
  set p : ℕ → ℝ × ℝ := fun k => toPlane H + wv (l.getD k 0) with hp
  set m := l.length - 1
  have hK : Convex ℝ (convexHull ℝ (region S) ∩ cell H) :=
    (convex_convexHull ℝ _).inter (convex_hexagon.vadd _)
  have getD_mem : ∀ i < l.length, l.getD i 0 ∈ l := fun i hi => by
    rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
  have hmem : ∀ i ≤ m, p i ∈ convexHull ℝ (region S) ∩ cell H := by
    intro i hi
    obtain ⟨j, hjd⟩ : ∃ j, l.getD i 0 = j := ⟨_, rfl⟩
    have hj : j ∈ pres b := hjd ▸ getD_mem i (by omega)
    have hpi : p i = toPlane H + wv j := by simp only [hp, hjd]
    rw [hpi]
    rw [pres, List.mem_filter] at hj
    refine ⟨subset_convexHull ℝ _ ?_, ⟨wv j, wv_mem j, rfl⟩⟩
    rcases Bool.or_eq_true _ _ |>.mp hj.2 with h | h
    · have h' : H + nb j ∈ S := by simpa [hb] using h
      refine mem_iUnion₂.mpr ⟨H + nb j, h', wv (j + 2), wv_mem _, ?_⟩
      show toPlane (H + nb j) + wv (j + 2) = _
      rw [toPlane_add, add_assoc, nb_wv j]
    · have h' : H + nb (j + 1) ∈ S := by simpa [hb] using h
      refine mem_iUnion₂.mpr ⟨H + nb (j + 1), h', wv (j + 4), wv_mem _, ?_⟩
      show toPlane (H + nb (j + 1)) + wv (j + 4) = _
      rw [toPlane_add, add_assoc, nb_wv' j]
  have hsort := List.pairwise_iff_getElem.mp (pres_sorted b)
  have lt_of : ∀ i j, i < j → j < l.length → l.getD i 0 < l.getD j 0 := by
    intro i j hij hj
    rw [List.getD_eq_getElem _ _ (hij.trans hj), List.getD_eq_getElem _ _ hj]
    exact hsort i j (hij.trans hj) hj hij
  have psub : ∀ i j, p i - p j = wv (l.getD i 0) - wv (l.getD j 0) := by
    intro i j; simp only [hp]; abel
  have hdet : ∀ i j, 1 ≤ i → i < j → j ≤ m → 0 ≤ HullPlane.det2 (p i - p 0) (p j - p 0) := by
    intro i j hi hij hj
    rw [psub, psub, det_wv]
    have := idetW_pos _ _ _ (lt_of 0 i (by omega) (by omega)) (lt_of i j hij (by omega))
    have : (0 : ℝ) < idetW (l.getD i 0) (l.getD j 0) (l.getD 0 0) := by exact_mod_cast this
    positivity
  have hne : ∀ i, 1 ≤ i → i ≤ m → p i ≠ p 0 := by
    intro i hi him e
    have e' : wv (l.getD i 0) = wv (l.getD 0 0) := by simpa [hp] using e
    have := lt_of 0 i (by omega) (by omega)
    rw [wv_inj e'] at this
    exact lt_irrefl _ this
  have hf := HullPlane.fan_le_volume hK p m hmem hdet hne
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) hf
  have hsum : ∑ i ∈ Finset.Ico 1 m, HullPlane.det2 (p i - p 0) (p (i + 1) - p 0) =
      (fanInt b : ℝ) / 9 := by
    rw [fanInt, Int.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [psub, psub, det_wv]
  rw [hsum]
  linarith

/-- **The local bound.** The hull of `S` contains a piece of the cell `H` of area at least
`rf S H / 6`. -/
theorem cell_inter_ge (S : Finset Cell) (H : Cell) :
    ENNReal.ofReal ((rf S H : ℝ) / 6) ≤ volume (convexHull ℝ (region S) ∩ cell H) := by
  classical
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (cell_inter_fan S H)
  rw [rf_eq]
  have hc := fan_check fun j => decide (H + nb j ∈ S)
  have : (3 * (rcount fun j => decide (H + nb j ∈ S) : ℤ) : ℝ)
      ≤ fanInt fun j => decide (H + nb j ∈ S) := by exact_mod_cast hc
  push_cast at this
  linarith

/-! ### Summing over the cells -/

lemma isCompact_hull (S : Finset Cell) : IsCompact (convexHull ℝ (region S)) := by
  rw [convexHull_region]
  exact (Set.Finite.isCompact_convexHull (𝕜 := ℝ) ((S.finite_toSet).image _)).add isCompact_hexagon

lemma cell_subset_hull {S : Finset Cell} {c : Cell} (hc : c ∈ S) :
    cell c ⊆ convexHull ℝ (region S) :=
  (subset_iUnion₂ (s := fun c (_ : c ∈ S) => toPlane c +ᵥ hexagon) c hc).trans
    (subset_convexHull ℝ _)

/-- **Reflex vertices enlarge the hull.** `area conv P ≥ n + R/6`, with `R` the number of reflex
vertices of the boundary. -/
theorem hull_ge_reflex (S : Finset Cell) :
    ENNReal.ofReal (S.card + (reflexCount S : ℝ) / 6) ≤ volume (convexHull ℝ (region S)) := by
  classical
  set K := convexHull ℝ (region S) with hKdef
  have hKm : MeasurableSet K := (isCompact_hull S).isClosed.measurableSet
  have hU : volume (⋃ c ∈ nbhd S, K ∩ cell c) = ∑ c ∈ nbhd S, volume (K ∩ cell c) := by
    apply measure_biUnion_finset₀
    · intro c _ d _ hcd
      show volume ((K ∩ cell c) ∩ (K ∩ cell d)) = 0
      refine measure_mono_null ?_ (volume_cell_inter hcd)
      intro x hx; exact ⟨hx.1.2, hx.2.2⟩
    · intro c _; exact (hKm.inter (isCompact_cell c).isClosed.measurableSet).nullMeasurableSet
  have hle : volume (⋃ c ∈ nbhd S, K ∩ cell c) ≤ volume K :=
    measure_mono (iUnion₂_subset fun c _ => inter_subset_left)
  rw [hU, ← Finset.sum_sdiff (subset_nbhd S)] at hle
  have hS : ∑ c ∈ S, volume (K ∩ cell c) = S.card := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [inter_eq_right.mpr (cell_subset_hull hc), volume_cell, Nat.cast_one]
  have hB : ENNReal.ofReal ((reflexCount S : ℝ) / 6) ≤ ∑ c ∈ nbhd S \ S, volume (K ∩ cell c) := by
    unfold reflexCount
    push_cast
    rw [Finset.sum_div, ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
    exact Finset.sum_le_sum fun c _ => cell_inter_ge S c
  rw [hS] at hle
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_natCast]
  calc (S.card : ENNReal) + ENNReal.ofReal ((reflexCount S : ℝ) / 6)
      ≤ ∑ c ∈ nbhd S \ S, volume (K ∩ cell c) + S.card := by rw [add_comm]; gcongr
    _ ≤ volume K := hle

/-! ### The main theorems -/

lemma lo_le_hi {S : Finset Cell} (hS : S.Nonempty) (f : Cell → ℤ) : lo S f ≤ hi S f := by
  obtain ⟨c, hc⟩ := hS
  exact (lo_le hc f).trans (le_hi hc f)

lemma latPerim_nonneg {S : Finset Cell} (hS : S.Nonempty) : 0 ≤ latPerim S := by
  have := lo_le_hi hS Prod.fst; have := lo_le_hi hS Prod.snd
  have := lo_le_hi hS (fun c => c.1 + c.2)
  simp only [latPerim, wid]; omega

/-- `λ(n) ≤ L(Q̂)` for every polyhex with `n` cells. -/
theorem lam_le_latPerim (S : Finset Cell) (hS : S.Nonempty) :
    (Item39.lam S.card : ℤ) ≤ latPerim S := by
  have hw := width_bound S hS
  have hL := latPerim_nonneg hS
  obtain ⟨q, hq⟩ : ∃ q : ℕ, (q : ℤ) = latPerim S + 3 := ⟨(latPerim S + 3).toNat, by omega⟩
  rw [← hq] at hw
  have hn : 1 ≤ S.card := Finset.card_pos.mpr hS
  have h1 : 12 * S.card - 4 < q ^ 2 := by
    have e1 : ((12 * S.card - 4 : ℕ) : ℤ) = 12 * S.card - 4 := by
      push_cast [Nat.cast_sub (by omega : 4 ≤ 12 * S.card)]; ring
    have e2 : ((q ^ 2 : ℕ) : ℤ) = (q : ℤ) ^ 2 := by push_cast; ring
    have : ((12 * S.card - 4 : ℕ) : ℤ) < ((q ^ 2 : ℕ) : ℤ) := by rw [e1, e2]; linarith
    exact_mod_cast this
  have h2 : Nat.sqrt (12 * S.card - 4) < q := Nat.sqrt_lt'.mpr h1
  unfold Item39.lam
  omega

/-- **The perimeter bound (Source, Section II.12, inequality part).** A polyhex with `n` cells and
`p` boundary edges has `area conv P ≥ n + (p − 6)/12`, in units of one cell. -/
theorem perimeter_bound (S : Finset Cell) (hS : IsPolyhex S) :
    ENNReal.ofReal (S.card + ((perim S : ℝ) - 6) / 12) ≤ volume (convexHull ℝ (region S)) := by
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hull_ge_reflex S)
  have h := reflex_ge_perimeter S hS
  have h' : ((perim S : ℤ) : ℝ) - 6 ≤ 2 * ((reflexCount S : ℤ) : ℝ) := by exact_mod_cast h
  push_cast at h'
  linarith

/-- **Theorem A of II.10, lattice form.** `6 (area conv P − n) ≥ L(Q̂)`, where `L(Q̂)` is the sum
of the widths of the centres in the three lattice directions. -/
theorem theoremA_width (S : Finset Cell) (hS : IsPolyhex S) :
    ENNReal.ofReal (S.card + (latPerim S : ℝ) / 6) ≤ volume (convexHull ℝ (region S)) := by
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hull_ge_reflex S)
  have h := reflex_ge_width S hS
  have h' : ((latPerim S : ℤ) : ℝ) ≤ ((reflexCount S : ℤ) : ℝ) := by exact_mod_cast h
  push_cast at h'
  linarith

/-- **Theorem A of II.10 (inequality).** Every polyhex with `n` cells satisfies
`6 (area conv P − n) ≥ λ(n) = ⌈√(12n − 3)⌉ − 3`. Here `λ(n) = Item39.lam n`, and
`Item39.lam_spec` gives `lam n + 3 = ⌈√(12n − 3)⌉` for `n ≥ 1`. -/
theorem theoremA (S : Finset Cell) (hS : IsPolyhex S) :
    ENNReal.ofReal (S.card + (Item39.lam S.card : ℝ) / 6) ≤ volume (convexHull ℝ (region S)) := by
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (theoremA_width S hS)
  have h := lam_le_latPerim S hS.1
  have h' : ((Item39.lam S.card : ℤ) : ℝ) ≤ ((latPerim S : ℤ) : ℝ) := by exact_mod_cast h
  push_cast at h'
  linarith

end DiscreteGeometry.Item25

namespace HexagonBounds

open MeasureTheory DiscreteGeometry.Item25

/-- **Theorem A of II.10 for regular hexagons.** In Euclidean coordinates, the hull of a polyhex
with `n` cells has area at least `n + λ(n)/6` cells. -/
theorem theoremA' (S : Finset (ℤ × ℤ)) (hS : IsPolyhex S) :
    volume hexagon * ENNReal.ofReal (S.card + (DiscreteGeometry.Item39.lam S.card : ℝ) / 6)
      ≤ volume (convexHull ℝ (region S)) := by
  rw [volume_convexHull_region]
  gcongr
  exact theoremA S ((isPolyhex_iff S).mp hS)

/-- **The perimeter bound for regular hexagons.** In Euclidean coordinates, the hull of a polyhex
with `n` cells and `p` boundary edges has area at least `n + (p − 6)/12` cells. -/
theorem perimeter_bound' (S : Finset (ℤ × ℤ)) (hS : IsPolyhex S) :
    volume hexagon * ENNReal.ofReal (S.card + ((perim S : ℝ) - 6) / 12)
      ≤ volume (convexHull ℝ (region S)) := by
  rw [volume_convexHull_region]
  gcongr
  exact perimeter_bound S ((isPolyhex_iff S).mp hS)

end HexagonBounds
