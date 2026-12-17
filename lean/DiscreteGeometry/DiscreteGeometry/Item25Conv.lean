import DiscreteGeometry.Item25Upper

/-!
# Item 25: equality in Theorem A forces a lattice hexagon

**Theorem (`theoremA_eq_iff`).** A polyhex with `n` cells has hull area `n + λ(n)/6` exactly
when it is a lattice hexagon with lattice perimeter `L = λ(n)`.

The proof does not use Pick's theorem. The lower bound of `Item25.lean` runs through the chain

  `area conv P ≥ n + ∑_H fan(H) ≥ n + R/6 ≥ n + L/6 ≥ n + λ(n)/6`,

where `fan(H)` is the area of the fan over the vertices of an outside cell `H` that are vertices
of cells of `P` (`hull_ge_fan`). If the two ends agree, every link is an equality
(`eq_tight`):

1. `R = L`. Then the count of last cells of the rows in direction `(1, 0)` equals the number of
   rows, so every row has exactly one last cell and is an interval (`row_interval`).
2. Every outside cell has a tight fan. A finite check (`fan_strict_left`, `fan_strict_right`)
   shows that the cell just left of a row may have, apart from the row, at most one neighbour in
   `P`, and only the one above it on the right or the one below it on the right. The same holds
   on the right end.

From these local facts the left ends `a(y)` of the rows move by `0` or `−1` from one row to the
next, and once they stop moving they never move again; the right ends `b(y)` stay and then move
by `−1` (`seq_shape`). So `a(y) = max(a(y₀) − (y − y₀), a(y₁))` and
`b(y) = min(b(y₀), b(y₁) + (y₁ − y))`, which says that `P` is the lattice hexagon cut out by
`y₀ ≤ c₂ ≤ y₁`, `a(y₁) ≤ c₁ ≤ b(y₀)` and `a(y₀) + y₀ ≤ c₁ + c₂ ≤ b(y₁) + y₁`.
-/

namespace DiscreteGeometry.Item25

open Polyhex MeasureTheory Set

/-! ### The fan bound summed over the outside cells -/

/-- The neighbour pattern of `H` in `S`. -/
def pat (S : Finset Cell) (H : Cell) : Fin 6 → Bool := fun j => decide (H + nb j ∈ S)

lemma fanInt_nonneg (b : Fin 6 → Bool) : 0 ≤ fanInt b := le_trans (by positivity) (fan_check b)

/-- `area conv P ≥ n + ∑_H fanInt(H) / 18` over the outside cells next to `P`. -/
theorem hull_ge_fan (S : Finset Cell) :
    ENNReal.ofReal (S.card + (∑ H ∈ nbhd S \ S, (fanInt (pat S H) : ℝ)) / 18)
      ≤ volume (convexHull ℝ (region S)) := by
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
  have hB : ENNReal.ofReal ((∑ H ∈ nbhd S \ S, (fanInt (pat S H) : ℝ)) / 18)
      ≤ ∑ c ∈ nbhd S \ S, volume (K ∩ cell c) := by
    rw [Finset.sum_div, ENNReal.ofReal_sum_of_nonneg (fun H _ => by
      have : (0 : ℝ) ≤ fanInt (pat S H) := by exact_mod_cast fanInt_nonneg _
      positivity)]
    exact Finset.sum_le_sum fun c _ => cell_inter_fan S c
  rw [hS] at hle
  have hnn : (0 : ℝ) ≤ (∑ H ∈ nbhd S \ S, (fanInt (pat S H) : ℝ)) / 18 := by
    have : (0 : ℝ) ≤ ∑ H ∈ nbhd S \ S, (fanInt (pat S H) : ℝ) :=
      Finset.sum_nonneg fun H _ => by exact_mod_cast fanInt_nonneg _
    positivity
  rw [ENNReal.ofReal_add (by positivity) hnn, ENNReal.ofReal_natCast]
  calc (S.card : ENNReal) + ENNReal.ofReal ((∑ H ∈ nbhd S \ S, (fanInt (pat S H) : ℝ)) / 18)
      ≤ ∑ c ∈ nbhd S \ S, volume (K ∩ cell c) + S.card := by rw [add_comm]; gcongr
    _ ≤ volume K := hle

/-- The fan is strictly larger than `rf / 6` when the cell left of a row end sees a forbidden
neighbour. -/
lemma fan_strict_left : ∀ b : Fin 6 → Bool, b 0 = true → b 3 = false →
    (b 2 = true ∨ b 4 = true ∨ (b 1 = true ∧ b 5 = true)) → 3 * (rcount b : ℤ) < fanInt b := by
  decide

/-- The mirror image for the cell right of a row end. -/
lemma fan_strict_right : ∀ b : Fin 6 → Bool, b 3 = true → b 0 = false →
    (b 1 = true ∨ b 5 = true ∨ (b 2 = true ∧ b 4 = true)) → 3 * (rcount b : ℤ) < fanInt b := by
  decide

/-- **The links of the chain are equalities.** -/
theorem eq_tight (S : Finset Cell) (hS : IsPolyhex S)
    (hv : volume (convexHull ℝ (region S)) = ENNReal.ofReal (S.card + (Item39.lam S.card : ℝ) / 6)) :
    (reflexCount S : ℤ) = latPerim S ∧ (Item39.lam S.card : ℤ) = latPerim S ∧
      ∀ H ∈ nbhd S \ S, fanInt (pat S H) = 3 * (rf S H : ℤ) := by
  have hf := hull_ge_fan S
  rw [hv, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hf
  have hRL := reflex_ge_width S hS
  have hlam := lam_le_latPerim S hS.1
  have hterm : ∀ H ∈ nbhd S \ S, 3 * (rf S H : ℤ) ≤ fanInt (pat S H) := fun H _ => by
    rw [rf_eq]; exact fan_check _
  have hsumZ : 3 * (reflexCount S : ℤ) ≤ ∑ H ∈ nbhd S \ S, fanInt (pat S H) := by
    unfold reflexCount; push_cast; rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
  have hR : (∑ H ∈ nbhd S \ S, fanInt (pat S H) : ℤ) ≤ 3 * Item39.lam S.card := by
    have : ((∑ H ∈ nbhd S \ S, fanInt (pat S H) : ℤ) : ℝ) ≤ 3 * (Item39.lam S.card : ℝ) := by
      push_cast; linarith
    exact_mod_cast this
  refine ⟨by omega, by omega, ?_⟩
  have hzero : ∑ H ∈ nbhd S \ S, (fanInt (pat S H) - 3 * (rf S H : ℤ)) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    have : (∑ H ∈ nbhd S \ S, (rf S H : ℤ)) = reflexCount S := by unfold reflexCount; push_cast; rfl
    rw [this]; omega
  intro H hH
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun H hH => sub_nonneg.mpr (hterm H hH))).mp hzero H hH
  omega

/-! ### Local consequences of a tight fan -/

lemma pat_true {S : Finset Cell} {H : Cell} {j : Fin 6} : pat S H j = true ↔ H + nb j ∈ S := by
  simp [pat]

lemma pat_false {S : Finset Cell} {H : Cell} {j : Fin 6} : pat S H j = false ↔ H + nb j ∉ S := by
  simp [pat]

lemma left_end {S : Finset Cell} {H : Cell} (htight : fanInt (pat S H) = 3 * (rf S H : ℤ))
    (h0 : H + nb 0 ∈ S) (h3 : H + nb 3 ∉ S) :
    H + nb 2 ∉ S ∧ H + nb 4 ∉ S ∧ ¬ (H + nb 1 ∈ S ∧ H + nb 5 ∈ S) := by
  rw [rf_eq] at htight
  by_contra hc
  have : pat S H 2 = true ∨ pat S H 4 = true ∨ (pat S H 1 = true ∧ pat S H 5 = true) := by
    simp only [pat_true]; tauto
  have := fan_strict_left (pat S H) (pat_true.mpr h0) (pat_false.mpr h3) this
  change 3 * (rcount (pat S H) : ℤ) < fanInt (pat S H) at this
  unfold pat at this htight
  omega

lemma right_end {S : Finset Cell} {H : Cell} (htight : fanInt (pat S H) = 3 * (rf S H : ℤ))
    (h3 : H + nb 3 ∈ S) (h0 : H + nb 0 ∉ S) :
    H + nb 1 ∉ S ∧ H + nb 5 ∉ S ∧ ¬ (H + nb 2 ∈ S ∧ H + nb 4 ∈ S) := by
  rw [rf_eq] at htight
  by_contra hc
  have : pat S H 1 = true ∨ pat S H 5 = true ∨ (pat S H 2 = true ∧ pat S H 4 = true) := by
    simp only [pat_true]; tauto
  have := fan_strict_right (pat S H) (pat_true.mpr h3) (pat_false.mpr h0) this
  change 3 * (rcount (pat S H) : ℤ) < fanInt (pat S H) at this
  unfold pat at this htight
  omega

/-! ### Rows are intervals -/

/-- The last cells of the rows in direction `(1, 0)`. -/
def ends (S : Finset Cell) : Finset Cell := S.filter fun c => c + (1, 0) ∉ S

lemma ends_card (S : Finset Cell) (hS : IsPolyhex S) (hRL : (reflexCount S : ℤ) = latPerim S) :
    ((ends S).card : ℤ) = wid S Prod.snd + 1 := by
  have h0 := pcount_add_wid_le S hS Prod.snd Prod.fst (1, 0)
    (fun c u hu => by have := (units_le hu).2.1; simp; omega) (fun c => by simp)
    (fun c => by simp)
  have h1 := pcount_add_wid_le S hS Prod.fst Prod.snd (0, 1)
    (fun c u hu => by have := (units_le hu).1; simp; omega) (fun c => by simp)
    (fun c => by simp)
  have h2 := pcount_add_wid_le S hS (fun c => c.1 + c.2) Prod.fst (1, -1)
    (fun c u hu => by have := (units_le hu).2.2; simp; omega) (fun c => by simp; ring)
    (fun c => by simp)
  have h3 := triangles_le S hS
  have h4 := reflexCount_eq S
  have e := Finset.card_filter_add_card_filter_not (s := S) (fun c => c + (1, 0) ∈ S)
  have he : (ends S).card = (S.filter fun c => ¬ (c + (1, 0) ∈ S)).card := rfl
  unfold latPerim at hRL
  unfold pcount at h0 h1 h2 h3 h4
  omega

lemma ends_image (S : Finset Cell) (hS : IsPolyhex S) :
    Finset.Icc (lo S Prod.snd) (hi S Prod.snd) ⊆ (ends S).image Prod.snd := by
  classical
  obtain ⟨c₀, h₀, e₀⟩ := exists_lo hS.1 Prod.snd
  obtain ⟨c₁, h₁, e₁⟩ := exists_hi hS.1 Prod.snd
  intro v hv
  rw [Finset.mem_Icc] at hv
  obtain ⟨c, hc, hcv⟩ := exists_val S hS Prod.snd
    (fun c u hu => by have := (units_le hu).2.1; simp; omega) h₀ h₁ (v := v) (by omega) (by omega)
  have hfib : (S.filter fun d => d.2 = v).Nonempty := ⟨c, by simp [hc, hcv]⟩
  obtain ⟨d, hd, hmax⟩ := Finset.exists_max_image _ Prod.fst hfib
  simp only [Finset.mem_filter] at hd
  refine Finset.mem_image.mpr ⟨d, ?_, hd.2⟩
  simp only [ends, Finset.mem_filter]
  refine ⟨hd.1, fun hdu => ?_⟩
  have := hmax (d + (1, 0)) (by simp [hdu, hd.2])
  simp at this

/-- **One last cell per row.** -/
lemma one_end (S : Finset Cell) (hS : IsPolyhex S) (hRL : (reflexCount S : ℤ) = latPerim S)
    {c d : Cell} (hc : c ∈ ends S) (hd : d ∈ ends S) (hcd : c.2 = d.2) : c = d := by
  have h1 := Finset.card_le_card (ends_image S hS)
  have h2 := Finset.card_image_le (s := ends S) (f := Prod.snd)
  have h3 := ends_card S hS hRL
  rw [Int.card_Icc] at h1
  have hlh : lo S Prod.snd ≤ hi S Prod.snd := lo_le_hi hS.1 _
  unfold wid at h3
  have heq : ((ends S).image Prod.snd).card = (ends S).card := by omega
  exact Finset.card_image_iff.mp heq hc hd hcd

/-- **Rows are intervals** when `R = L`. -/
lemma row_interval (S : Finset Cell) (hS : IsPolyhex S) (hRL : (reflexCount S : ℤ) = latPerim S)
    {x z w y : ℤ} (hx : (x, y) ∈ S) (hz : (z, y) ∈ S) (hxw : x ≤ w) (hwz : w ≤ z) :
    (w, y) ∈ S := by
  classical
  by_contra hw
  have hxw' : x < w := lt_of_le_of_ne hxw (by rintro rfl; exact hw hx)
  have hwz' : w < z := lt_of_le_of_ne hwz (by rintro rfl; exact hw hz)
  have hA : (S.filter fun c => c.2 = y ∧ c.1 < w).Nonempty := ⟨(x, y), by simp [hx, hxw']⟩
  have hB : (S.filter fun c => c.2 = y ∧ w < c.1).Nonempty := ⟨(z, y), by simp [hz, hwz']⟩
  obtain ⟨c, hc, hcmax⟩ := Finset.exists_max_image _ Prod.fst hA
  obtain ⟨d, hd, hdmax⟩ := Finset.exists_max_image _ Prod.fst hB
  simp only [Finset.mem_filter] at hc hd
  have hce : c ∈ ends S := by
    simp only [ends, Finset.mem_filter]
    refine ⟨hc.1, fun h => ?_⟩
    by_cases hlt : c.1 + 1 < w
    · have := hcmax (c + (1, 0)) (by simp [h, hc.2.1, hlt])
      simp at this
    · have hcw : c + (1, 0) = (w, y) := by
        ext
        · simp; omega
        · simp [hc.2.1]
      rw [hcw] at h; exact hw h
  have hde : d ∈ ends S := by
    simp only [ends, Finset.mem_filter]
    refine ⟨hd.1, fun h => ?_⟩
    have := hdmax (d + (1, 0)) (by simp [h, hd.2.1]; omega)
    simp at this
  have hcd := one_end S hS hRL hce hde (by rw [hc.2.1, hd.2.1])
  have h1 := hc.2.2; have h2 := hd.2.2
  rw [hcd] at h1
  omega

lemma units_snd {u : Cell} (hu : u ∈ units) : -1 ≤ u.2 ∧ u.2 ≤ 1 := by
  simp only [units, Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with h | h | h | h | h | h <;> subst h <;> decide

/-- Two consecutive rows of a polyhex contain adjacent cells. -/
lemma rows_adj (S : Finset Cell) :
    ∀ {u v : (S : Set Cell)} (_ : (hexGraph.induce (S : Set Cell)).Walk u v) (y : ℤ),
      (u : Cell).2 ≤ y → y < (v : Cell).2 →
        ∃ c ∈ S, ∃ c' ∈ S, c.2 = y ∧ c'.2 = y + 1 ∧ c' - c ∈ units := by
  intro u v p
  induction p with
  | nil => intro y h1 h2; omega
  | @cons a b _ h p ih =>
    intro y h1 h2
    have hab : (b : Cell) - a ∈ units := h
    have hb := units_snd hab
    simp only [Prod.snd_sub] at hb
    by_cases hc : (a : Cell).2 = y ∧ (b : Cell).2 = y + 1
    · exact ⟨a, a.2, b, b.2, hc.1, hc.2, hab⟩
    · exact ih y (by omega) h2

/-! ### The shape of the row ends -/

lemma int_up {m : ℤ} {P : ℤ → Prop} (h0 : P m) (h1 : ∀ n, m ≤ n → P n → P (n + 1)) :
    ∀ n, m ≤ n → P n := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = m + k := ⟨(n - m).toNat, by omega⟩
  clear hn
  induction k with
  | zero => simpa using h0
  | succ k ih =>
    have := h1 (m + k) (by omega) ih
    push_cast; rwa [← add_assoc]

/-- A sequence whose steps are `−1` or `0`, and which never steps by `−1` after a step `0`, is
`max(f y₀ − (y − y₀), f y₁)`. -/
lemma seq_shape (f : ℤ → ℤ) (y0 y1 : ℤ)
    (hstep : ∀ y, y0 ≤ y → y < y1 → f (y + 1) = f y - 1 ∨ f (y + 1) = f y)
    (hconv : ∀ y, y0 < y → y < y1 → f y = f (y - 1) → f (y + 1) = f y) :
    ∀ y, y0 ≤ y → y ≤ y1 → f y = max (f y0 - (y - y0)) (f y1) := by
  have hdec : ∀ y z, y0 ≤ y → y ≤ z → z ≤ y1 → f z ≤ f y ∧ f y - (z - y) ≤ f z := by
    intro y z hy hyz
    refine int_up (P := fun z => z ≤ y1 → f z ≤ f y ∧ f y - (z - y) ≤ f z) ?_ ?_ z hyz
    · intro _; simp
    · intro z hz' ih hz
      have := hstep z (by omega) (by omega)
      have := ih (by omega)
      omega
  have hflat : ∀ y, y0 < y → y ≤ y1 → f y = f (y - 1) →
      ∀ z, y ≤ z → z ≤ y1 → f z = f y ∧ f (z - 1) = f y := by
    intro y hy hy1 heq z hyz
    refine int_up (P := fun z => z ≤ y1 → f z = f y ∧ f (z - 1) = f y) ?_ ?_ z hyz
    · intro _; exact ⟨rfl, heq.symm⟩
    · intro z hz' ih hz
      obtain ⟨h1, h2⟩ := ih (by omega)
      have := hconv z (by omega) (by omega) (by rw [h1, h2])
      exact ⟨by rw [this, h1], by rw [add_sub_cancel_right, h1]⟩
  have hstrict : ∀ y, y0 ≤ y → y ≤ y1 → (∀ z, y0 < z → z ≤ y → f z ≠ f (z - 1)) →
      f y = f y0 - (y - y0) := by
    intro y hy
    refine int_up (P := fun y => y ≤ y1 → (∀ z, y0 < z → z ≤ y → f z ≠ f (z - 1)) →
      f y = f y0 - (y - y0)) ?_ ?_ y hy
    · intro _ _; simp
    · intro z hz ih hz1 hall
      have h1 := hstep z hz (by omega)
      have h2 := ih (by omega) (fun w hw1 hw2 => hall w hw1 (by omega))
      have h3 := hall (z + 1) (by omega) le_rfl
      rw [add_sub_cancel_right] at h3
      omega
  intro y hy hy1
  by_cases hall : ∀ z, y0 < z → z ≤ y → f z ≠ f (z - 1)
  · have h1 := hstrict y hy hy1 hall
    have h2 := (hdec y y1 hy hy1 le_rfl).1
    rw [max_eq_left (by omega)]; exact h1
  · push Not at hall
    obtain ⟨z, hz0, hzy, hzeq⟩ := hall
    have h1 := (hflat z hz0 (by omega) hzeq y hzy hy1).1
    have h2 := (hflat z hz0 (by omega) hzeq y1 (by omega) le_rfl).1
    have h3 := (hdec y0 y le_rfl hy hy1).2
    rw [max_eq_right (by omega)]; omega

lemma left_facts {S : Finset Cell}
    (htight : ∀ H ∈ nbhd S \ S, fanInt (pat S H) = 3 * (rf S H : ℤ)) {a y : ℤ}
    (ha : (a, y) ∈ S) (ha1 : (a - 1, y) ∉ S) (ha2 : (a - 2, y) ∉ S) :
    (a - 2, y + 1) ∉ S ∧ (a - 1, y - 1) ∉ S ∧ ¬ ((a - 1, y + 1) ∈ S ∧ (a, y - 1) ∈ S) := by
  set H : Cell := (a - 1, y)
  have e0 : H + nb 0 = (a, y) := Prod.ext (by simp [H, nb]; try ring) (by simp [H, nb]; try ring)
  have e1 : H + nb 1 = (a - 1, y + 1) := Prod.ext (by simp [H, nb]; try ring) (by simp [H, nb]; try ring)
  have e2 : H + nb 2 = (a - 2, y + 1) := Prod.ext (by simp [H, nb]; try ring) (by simp [H, nb]; try ring)
  have e3 : H + nb 3 = (a - 2, y) := Prod.ext (by simp [H, nb]; try ring) (by simp [H, nb]; try ring)
  have e4 : H + nb 4 = (a - 1, y - 1) := Prod.ext (by simp [H, nb]; try ring) (by simp [H, nb]; try ring)
  have e5 : H + nb 5 = (a, y - 1) := Prod.ext (by simp [H, nb]; try ring) (by simp [H, nb]; try ring)
  have hH : H ∈ nbhd S \ S := Finset.mem_sdiff.mpr ⟨mem_nbhd 0 (by rw [e0]; exact ha), ha1⟩
  have := left_end (htight H hH) (by rw [e0]; exact ha) (by rw [e3]; exact ha2)
  rwa [e1, e2, e4, e5] at this

lemma right_facts {S : Finset Cell}
    (htight : ∀ H ∈ nbhd S \ S, fanInt (pat S H) = 3 * (rf S H : ℤ)) {b y : ℤ}
    (hb : (b, y) ∈ S) (hb1 : (b + 1, y) ∉ S) (hb2 : (b + 2, y) ∉ S) :
    (b + 1, y + 1) ∉ S ∧ (b + 2, y - 1) ∉ S ∧ ¬ ((b, y + 1) ∈ S ∧ (b + 1, y - 1) ∈ S) := by
  set H : Cell := (b + 1, y)
  have e0 : H + nb 0 = (b + 2, y) := Prod.ext (by simp [H, nb]; try ring) (by simp [H, nb]; try ring)
  have e1 : H + nb 1 = (b + 1, y + 1) := Prod.ext (by simp [H, nb]; try ring) (by simp [H, nb]; try ring)
  have e2 : H + nb 2 = (b, y + 1) := Prod.ext (by simp [H, nb]; try ring) (by simp [H, nb]; try ring)
  have e3 : H + nb 3 = (b, y) := Prod.ext (by simp [H, nb]; try ring) (by simp [H, nb]; try ring)
  have e4 : H + nb 4 = (b + 1, y - 1) := Prod.ext (by simp [H, nb]; try ring) (by simp [H, nb]; try ring)
  have e5 : H + nb 5 = (b + 2, y - 1) := Prod.ext (by simp [H, nb]; try ring) (by simp [H, nb]; try ring)
  have hH : H ∈ nbhd S \ S := Finset.mem_sdiff.mpr ⟨mem_nbhd 3 (by rw [e3]; exact hb), hb1⟩
  have := right_end (htight H hH) (by rw [e3]; exact hb) (by rw [e0]; exact hb2)
  rwa [e1, e2, e4, e5] at this

lemma units_up {u : Cell} (hu : u ∈ units) (h : u.2 = 1) : u.1 = 0 ∨ u.1 = -1 := by
  simp only [units, Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with h' | h' | h' | h' | h' | h' <;> subst h' <;> simp at h ⊢

/-! ### The theorem -/

/-- The first cell of row `y`. -/
noncomputable def rowMin (S : Finset Cell) (y : ℤ) : ℤ :=
  if h : (S.filter fun c => c.2 = y).Nonempty then
    ((S.filter fun c => c.2 = y).image Prod.fst).min' (h.image Prod.fst) else 0

/-- The last cell of row `y`. -/
noncomputable def rowMax (S : Finset Cell) (y : ℤ) : ℤ :=
  if h : (S.filter fun c => c.2 = y).Nonempty then
    ((S.filter fun c => c.2 = y).image Prod.fst).max' (h.image Prod.fst) else 0

lemma rowMin_spec (S : Finset Cell) (y : ℤ) (h : (S.filter fun c => c.2 = y).Nonempty) :
    (rowMin S y, y) ∈ S ∧ ∀ x, (x, y) ∈ S → rowMin S y ≤ x := by
  rw [rowMin, dif_pos h]
  constructor
  · obtain ⟨c, hc, e⟩ := Finset.mem_image.mp (Finset.min'_mem _ (h.image Prod.fst))
    simp only [Finset.mem_filter] at hc
    rw [← e, ← hc.2]; exact hc.1
  · intro x hx
    have hmem : x ∈ (S.filter fun c => c.2 = y).image Prod.fst :=
      Finset.mem_image.mpr ⟨(x, y), Finset.mem_filter.mpr ⟨hx, rfl⟩, rfl⟩
    exact Finset.min'_le _ x hmem

lemma rowMax_spec (S : Finset Cell) (y : ℤ) (h : (S.filter fun c => c.2 = y).Nonempty) :
    (rowMax S y, y) ∈ S ∧ ∀ x, (x, y) ∈ S → x ≤ rowMax S y := by
  rw [rowMax, dif_pos h]
  constructor
  · obtain ⟨c, hc, e⟩ := Finset.mem_image.mp (Finset.max'_mem _ (h.image Prod.fst))
    simp only [Finset.mem_filter] at hc
    rw [← e, ← hc.2]; exact hc.1
  · intro x hx
    have hmem : x ∈ (S.filter fun c => c.2 = y).image Prod.fst :=
      Finset.mem_image.mpr ⟨(x, y), Finset.mem_filter.mpr ⟨hx, rfl⟩, rfl⟩
    exact Finset.le_max' _ x hmem

/-- **Rows that are intervals and tight fans force a lattice hexagon.** -/
theorem latticeHex_of_rows (S : Finset Cell) (hS : IsPolyhex S)
    (hint : ∀ {x z w y : ℤ}, (x, y) ∈ S → (z, y) ∈ S → x ≤ w → w ≤ z → (w, y) ∈ S)
    (htight : ∀ H ∈ nbhd S \ S, fanInt (pat S H) = 3 * (rf S H : ℤ)) :
    IsLatticeHex S := by
  classical
  set y0 := lo S Prod.snd
  set y1 := hi S Prod.snd
  obtain ⟨u0, hu0, eu0⟩ := exists_lo hS.1 Prod.snd
  obtain ⟨u1, hu1, eu1⟩ := exists_hi hS.1 Prod.snd
  have hne : ∀ y, y0 ≤ y → y ≤ y1 → (S.filter fun c => c.2 = y).Nonempty := by
    intro y h0 h1
    obtain ⟨c, hc, hcy⟩ := exists_val S hS Prod.snd
      (fun c u hu => by have := (units_le hu).2.1; simp; omega) hu0 hu1 (v := y) (by omega)
      (by omega)
    exact ⟨c, by simp [hc, hcy]⟩
  obtain ⟨A, hAdef⟩ : ∃ A, A = rowMin S := ⟨_, rfl⟩
  obtain ⟨B, hBdef⟩ : ∃ B, B = rowMax S := ⟨_, rfl⟩
  have hA : ∀ y, y0 ≤ y → y ≤ y1 → (A y, y) ∈ S ∧ ∀ x, (x, y) ∈ S → A y ≤ x := fun y h0 h1 =>
    hAdef ▸ rowMin_spec S y (hne y h0 h1)
  have hB : ∀ y, y0 ≤ y → y ≤ y1 → (B y, y) ∈ S ∧ ∀ x, (x, y) ∈ S → x ≤ B y := fun y h0 h1 =>
    hBdef ▸ rowMax_spec S y (hne y h0 h1)
  have hrow : ∀ y, y0 ≤ y → y ≤ y1 → ∀ x, (x, y) ∈ S ↔ A y ≤ x ∧ x ≤ B y := by
    intro y h0 h1 x
    constructor
    · intro hx; exact ⟨(hA y h0 h1).2 x hx, (hB y h0 h1).2 x hx⟩
    · rintro ⟨h2, h3⟩; exact hint (hA y h0 h1).1 (hB y h0 h1).1 h2 h3
  have hl : ∀ y, y0 ≤ y → y ≤ y1 → (A y - 2, y + 1) ∉ S ∧ (A y - 1, y - 1) ∉ S ∧
      ¬ ((A y - 1, y + 1) ∈ S ∧ (A y, y - 1) ∈ S) := by
    intro y h0 h1
    exact left_facts htight (hA y h0 h1).1 (fun h => by have := (hA y h0 h1).2 _ h; omega)
      (fun h => by have := (hA y h0 h1).2 _ h; omega)
  have hr : ∀ y, y0 ≤ y → y ≤ y1 → (B y + 1, y + 1) ∉ S ∧ (B y + 2, y - 1) ∉ S ∧
      ¬ ((B y, y + 1) ∈ S ∧ (B y + 1, y - 1) ∈ S) := by
    intro y h0 h1
    exact right_facts htight (hB y h0 h1).1 (fun h => by have := (hB y h0 h1).2 _ h; omega)
      (fun h => by have := (hB y h0 h1).2 _ h; omega)
  -- consecutive rows
  have hstep : ∀ y, y0 ≤ y → y < y1 →
      (A (y + 1) = A y - 1 ∨ A (y + 1) = A y) ∧ (B (y + 1) = B y - 1 ∨ B (y + 1) = B y) := by
    intro y h0 h1
    obtain ⟨p⟩ := hS.2.preconnected ⟨u0, hu0⟩ ⟨u1, hu1⟩
    obtain ⟨c, hc, c', hc', hcy, hcy', hcu⟩ := rows_adj S p y (by simp only; omega)
      (by simp only; omega)
    have hd := units_up hcu (by simp [hcy, hcy'])
    simp only [Prod.fst_sub] at hd
    have hcS : (c.1, y) ∈ S := by rw [← hcy]; exact hc
    have hcS' : (c'.1, y + 1) ∈ S := by rw [← hcy']; exact hc'
    have r0 := (hrow y h0 h1.le c.1).mp hcS
    have r1 := (hrow (y + 1) (by omega) h1 c'.1).mp hcS'
    have l0 := hl y h0 h1.le
    have l1 := hl (y + 1) (by omega) h1
    have q0 := hr y h0 h1.le
    have q1 := hr (y + 1) (by omega) h1
    rw [add_sub_cancel_right] at l1 q1
    refine ⟨?_, ?_⟩
    · have i1 : A y - 1 ≤ A (y + 1) := by
        by_contra hlt
        exact l0.1 ((hrow (y + 1) (by omega) h1 _).mpr ⟨by omega, by omega⟩)
      have i2 : A (y + 1) ≤ A y := by
        by_contra hlt
        exact l1.2.1 ((hrow y h0 h1.le _).mpr ⟨by omega, by omega⟩)
      omega
    · have i1 : B (y + 1) ≤ B y := by
        by_contra hlt
        exact q0.1 ((hrow (y + 1) (by omega) h1 _).mpr ⟨by omega, by omega⟩)
      have i2 : B y - 1 ≤ B (y + 1) := by
        by_contra hlt
        exact q1.2.1 ((hrow y h0 h1.le _).mpr ⟨by omega, by omega⟩)
      omega
  have hy01 : y0 ≤ y1 := lo_le_hi hS.1 _
  -- the left ends
  have hAshape := seq_shape A y0 y1 (fun y h0 h1 => (hstep y h0 h1).1) (by
    intro y h0 h1 heq
    rcases (hstep y h0.le h1).1 with h | h
    · exfalso
      have := (hl y h0.le h1.le).2.2
      apply this
      constructor
      · rw [show A y - 1 = A (y + 1) by omega]; exact (hA (y + 1) (by omega) (by omega)).1
      · rw [heq]; exact (hA (y - 1) (by omega) (by omega)).1
    · exact h)
  -- the right ends, read backwards
  obtain ⟨g, hgdef⟩ : ∃ g : ℤ → ℤ, g = fun t => -B (y0 + y1 - t) := ⟨_, rfl⟩
  have hgshape := seq_shape g y0 y1 (by
    intro t h0 h1
    simp only [hgdef]
    have := (hstep (y0 + y1 - t - 1) (by omega) (by omega)).2
    rw [show y0 + y1 - t - 1 + 1 = y0 + y1 - t by ring] at this
    rw [show y0 + y1 - (t + 1) = y0 + y1 - t - 1 by ring]
    omega) (by
    intro t h0 h1 heq
    simp only [hgdef] at heq ⊢
    set y := y0 + y1 - t
    have e1 : y0 + y1 - (t - 1) = y + 1 := by simp only [y]; ring
    have e2 : y0 + y1 - (t + 1) = y - 1 := by simp only [y]; ring
    rw [e1] at heq; rw [e2]
    have hs1 := (hstep (y - 1) (by omega) (by omega)).2
    rw [sub_add_cancel] at hs1
    rcases hs1 with h | h
    · exfalso
      have := (hr y (by omega) (by omega)).2.2
      apply this
      constructor
      · rw [show B y = B (y + 1) by omega]; exact (hB (y + 1) (by omega) (by omega)).1
      · rw [show B y + 1 = B (y - 1) by omega]; exact (hB (y - 1) (by omega) (by omega)).1
    · omega)
  have hBshape : ∀ y, y0 ≤ y → y ≤ y1 → B y = min (B y0) (B y1 + (y1 - y)) := by
    intro y h0 h1
    have := hgshape (y0 + y1 - y) (by omega) (by omega)
    simp only [hgdef] at this
    rw [show y0 + y1 - (y0 + y1 - y) = y by ring, show y0 + y1 - y0 = y1 by ring,
      show y0 + y1 - y1 = y0 by ring] at this
    rw [min_def]; split_ifs <;> omega
  -- the hexagon
  refine isLatticeHex_iff.mpr ⟨A y1, B y0, y0, y1, A y0 + y0, B y1 + y1, hS.1, ?_⟩
  ext c
  rw [mem_hexSet]
  constructor
  · intro hc
    have h0 : y0 ≤ c.2 := lo_le hc _
    have h1 : c.2 ≤ y1 := le_hi hc _
    have hr' := (hrow c.2 h0 h1 c.1).mp (by simpa using hc)
    have ha := hAshape c.2 h0 h1
    have hb := hBshape c.2 h0 h1
    rw [ha, max_le_iff] at hr'
    rw [hb, le_min_iff] at hr'
    refine ⟨hr'.1.2, hr'.2.1, h0, h1, by omega, by omega⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    have ha := hAshape c.2 h3 h4
    have hb := hBshape c.2 h3 h4
    have := (hrow c.2 h3 h4 c.1).mpr ⟨by rw [ha, max_le_iff]; omega,
      by rw [hb, le_min_iff]; omega⟩
    simpa using this

/-- **Equality forces a lattice hexagon.** -/
theorem eq_latticeHex (S : Finset Cell) (hS : IsPolyhex S)
    (hv : volume (convexHull ℝ (region S)) = ENNReal.ofReal (S.card + (Item39.lam S.card : ℝ) / 6)) :
    IsLatticeHex S := by
  obtain ⟨hRL, -, htight⟩ := eq_tight S hS hv
  exact latticeHex_of_rows S hS (fun hx hz hxw hwz => row_interval S hS hRL hx hz hxw hwz) htight

/-- **Item 25, Theorem A with its equality case.** A polyhex with `n` cells has hull area
`n + λ(n)/6` exactly when it is a lattice hexagon with lattice perimeter `λ(n)`. -/
theorem theoremA_eq_iff (S : Finset Cell) (hS : IsPolyhex S) :
    volume (convexHull ℝ (region S)) = ENNReal.ofReal (S.card + (Item39.lam S.card : ℝ) / 6) ↔
      IsLatticeHex S ∧ latPerim S = Item39.lam S.card := by
  constructor
  · intro hv
    exact ⟨eq_latticeHex S hS hv, (eq_tight S hS hv).2.1.symm⟩
  · rintro ⟨hL, he⟩
    rw [latticeHex_hull hL, he]
    norm_num

end DiscreteGeometry.Item25
