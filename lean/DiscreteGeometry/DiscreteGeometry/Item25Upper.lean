import DiscreteGeometry.Item25

/-!
# Item 25. Lattice hexagons attain Source's bound

The hexagonal hull of a finite set `S` of cells is the set of lattice points `c` with the three
coordinates `c₁`, `c₂`, `c₁ + c₂` between their smallest and largest values on `S`. A lattice
hexagon (Source, II.10) is a set of cells equal to its hexagonal hull. This file proves the upper
bound

* `hull_le_hexHull`: `area conv P ≤ N̂ + L(Q̂)/6` for every nonempty finite set of cells, where
  `N̂` is the number of lattice points of the hexagonal hull,

by Steiner's construction (the cell is a sum of three segments, and adding a segment to a convex
set adds at most its length times the width) and an exact area count for the hexagonal hull of the
centres. With the lower bound of `Item25.lean` this gives

* `latticeHex_hull`: a lattice hexagon with `n` cells has hull area exactly `n + L/6`, which is
  Source's formula `area = n + (p − 6)/12` for lattice hexagons (`latticeHex_perim`).
-/

namespace DiscreteGeometry.Item25

open Polyhex MeasureTheory Set
open scoped Pointwise

/-! ### The hexagonal hull -/

/-- The lattice points with `m₁ ≤ c₁ ≤ M₁`, `m₂ ≤ c₂ ≤ M₂`, `m₃ ≤ c₁ + c₂ ≤ M₃`. -/
def hexSet (m1 M1 m2 M2 m3 M3 : ℤ) : Finset Cell :=
  ((Finset.Icc m1 M1) ×ˢ (Finset.Icc m2 M2)).filter fun c => m3 ≤ c.1 + c.2 ∧ c.1 + c.2 ≤ M3

lemma mem_hexSet {m1 M1 m2 M2 m3 M3 : ℤ} {c : Cell} :
    c ∈ hexSet m1 M1 m2 M2 m3 M3 ↔
      m1 ≤ c.1 ∧ c.1 ≤ M1 ∧ m2 ≤ c.2 ∧ c.2 ≤ M2 ∧ m3 ≤ c.1 + c.2 ∧ c.1 + c.2 ≤ M3 := by
  simp only [hexSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  tauto

/-- The lattice points of the hexagonal hull of `S`. -/
def hexHull (S : Finset Cell) : Finset Cell :=
  hexSet (lo S Prod.fst) (hi S Prod.fst) (lo S Prod.snd) (hi S Prod.snd)
    (lo S fun c => c.1 + c.2) (hi S fun c => c.1 + c.2)

lemma subset_hexHull (S : Finset Cell) : S ⊆ hexHull S := by
  intro c hc
  rw [hexHull, mem_hexSet]
  exact ⟨lo_le hc _, le_hi hc _, lo_le hc _, le_hi hc _, lo_le hc (fun c => c.1 + c.2),
    le_hi hc (fun c => c.1 + c.2)⟩

/-- A lattice hexagon: a nonempty set of cells equal to the set of lattice points of its
hexagonal hull. -/
def IsLatticeHex (S : Finset Cell) : Prop := S.Nonempty ∧ hexHull S = S

/-- The number of lattice points of a hexagon: `2N = (s+1)(s+2) − x(x+1) − y(y+1) − z(z+1)`. -/
lemma card_hexSet (m1 M1 m2 M2 m3 M3 : ℤ)
    (g1 : m3 ≥ m1 + m2) (g2 : M3 ≥ M1 + m2) (g3 : M3 ≥ m1 + M2) (g4 : M3 ≤ M1 + M2)
    (g5 : m3 ≤ M1 + m2) (g6 : m3 ≤ m1 + M2) (g7 : m1 ≤ M1) (g8 : m2 ≤ M2) :
    2 * ((hexSet m1 M1 m2 M2 m3 M3).card : ℤ) = (M3 - m1 - m2 + 1) * (M3 - m1 - m2 + 2)
      - (M3 - M1 - m2) * (M3 - M1 - m2 + 1) - (M3 - m1 - M2) * (M3 - m1 - M2 + 1)
      - (m3 - m1 - m2) * (m3 - m1 - m2 + 1) := by
  classical
  obtain ⟨s, rfl⟩ : ∃ s, M3 = s + m1 + m2 := ⟨M3 - m1 - m2, by ring⟩
  obtain ⟨x, rfl⟩ : ∃ x, M1 = s + m1 - x := ⟨s + m1 - M1, by ring⟩
  obtain ⟨y, rfl⟩ : ∃ y, M2 = s + m2 - y := ⟨s + m2 - M2, by ring⟩
  obtain ⟨z, rfl⟩ : ∃ z, m3 = z + m1 + m2 := ⟨m3 - m1 - m2, by ring⟩
  set H := hexSet m1 (s + m1 - x) m2 (s + m2 - y) (z + m1 + m2) (s + m1 + m2)
  have hx : 0 ≤ x := by omega
  have hy : 0 ≤ y := by omega
  have hz : 0 ≤ z := by omega
  have hs : 0 ≤ s := by omega
  have heq : H ∪ tri (s + m1 - x + 1) m2 (x - 1) ∪ tri m1 (s + m2 - y + 1) (y - 1) ∪
      tri m1 m2 (z - 1) = tri m1 m2 s := by
    ext c
    simp only [H, Finset.mem_union, mem_tri, mem_hexSet]
    omega
  have d1 : Disjoint H (tri (s + m1 - x + 1) m2 (x - 1)) := by
    rw [Finset.disjoint_left]; intro c hc hc'; rw [mem_tri] at hc'; rw [mem_hexSet] at hc; omega
  have d2 : Disjoint (H ∪ tri (s + m1 - x + 1) m2 (x - 1)) (tri m1 (s + m2 - y + 1) (y - 1)) := by
    rw [Finset.disjoint_left]; intro c hc hc'; rw [mem_tri] at hc'
    rcases Finset.mem_union.mp hc with hc | hc
    · rw [mem_hexSet] at hc; omega
    · rw [mem_tri] at hc; omega
  have d3 : Disjoint (H ∪ tri (s + m1 - x + 1) m2 (x - 1) ∪ tri m1 (s + m2 - y + 1) (y - 1))
      (tri m1 m2 (z - 1)) := by
    rw [Finset.disjoint_left]; intro c hc hc'; rw [mem_tri] at hc'
    rcases Finset.mem_union.mp hc with hc | hc
    · rcases Finset.mem_union.mp hc with hc | hc
      · rw [mem_hexSet] at hc; omega
      · rw [mem_tri] at hc; omega
    · rw [mem_tri] at hc; omega
  have hc := congrArg Finset.card heq
  rw [Finset.card_union_of_disjoint d3, Finset.card_union_of_disjoint d2,
    Finset.card_union_of_disjoint d1] at hc
  have cT := card_tri m1 m2 (s + 1).toNat
  have c1 := card_tri (s + m1 - x + 1) m2 x.toNat
  have c2 := card_tri m1 (s + m2 - y + 1) y.toNat
  have c3 := card_tri m1 m2 z.toNat
  have es : ((s + 1).toNat : ℤ) = s + 1 := by omega
  have ex : (x.toNat : ℤ) = x := by omega
  have ey : (y.toNat : ℤ) = y := by omega
  have ez : (z.toNat : ℤ) = z := by omega
  rw [es, show s + 1 - 1 = s by ring] at cT
  rw [ex] at c1
  rw [ey] at c2
  rw [ez] at c3
  have cT' := congrArg (fun n : ℕ => (n : ℤ)) cT
  have c1' := congrArg (fun n : ℕ => (n : ℤ)) c1
  have c2' := congrArg (fun n : ℕ => (n : ℤ)) c2
  have c3' := congrArg (fun n : ℕ => (n : ℤ)) c3
  have hc' := congrArg (fun n : ℕ => (n : ℤ)) hc
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, es, ex, ey, ez] at cT' c1' c2' c3' hc'
  have e1 : s + m1 + m2 - m1 - m2 = s := by ring
  have e2 : s + m1 + m2 - (s + m1 - x) - m2 = x := by ring
  have e3 : s + m1 + m2 - m1 - (s + m2 - y) = y := by ring
  have e4 : z + m1 + m2 - m1 - m2 = z := by ring
  rw [e1, e2, e3, e4]
  linarith

/-! ### The area of the hexagonal hull of the centres -/

/-- A point satisfying the three triangle inequalities lies in the lattice triangle. -/
lemma mem_tri_of {m1 m2 s : ℝ} (hs : 0 ≤ s) {p : ℝ × ℝ} (h1 : m1 ≤ p.1) (h2 : m2 ≤ p.2)
    (h3 : p.1 + p.2 ≤ m1 + m2 + s) : p ∈ HullPlane.tri (m1, m2) (m1 + s, m2) (m1, m2 + s) := by
  rcases hs.eq_or_lt with h0 | h0
  · subst h0
    have e1 : p.1 = m1 := by linarith
    have e2 : p.2 = m2 := by linarith
    refine ⟨(0, 0), ⟨le_rfl, le_rfl, by norm_num⟩, ?_⟩
    ext <;> simp [e1, e2]
  · refine ⟨((p.1 - m1) / s, (p.2 - m2) / s), ⟨?_, ?_, ?_⟩, ?_⟩
    · exact div_nonneg (by linarith) h0.le
    · exact div_nonneg (by linarith) h0.le
    · rw [← add_div, div_le_one h0]; linarith
    · ext <;> simp <;> field_simp <;> ring

lemma volume_tri' (a1 a2 t : ℝ) :
    volume (HullPlane.tri (a1, a2) (a1 + t, a2) (a1, a2 + t)) = ENNReal.ofReal (t ^ 2 / 2) := by
  rw [HullPlane.volume_tri]
  congr 1
  simp only [HullPlane.det2, Prod.fst_sub, Prod.snd_sub]
  rw [show (a1 + t - a1) * (a2 + t - a2) - (a2 - a2) * (a1 - a1) = t ^ 2 by ring,
    abs_of_nonneg (by positivity)]

/-- The real hexagon `m₁ ≤ p₁ ≤ M₁`, `m₂ ≤ p₂ ≤ M₂`, `m₃ ≤ p₁ + p₂ ≤ M₃`. -/
def rhex (m1 M1 m2 M2 m3 M3 : ℝ) : Set (ℝ × ℝ) :=
  {p | m1 ≤ p.1 ∧ p.1 ≤ M1 ∧ m2 ≤ p.2 ∧ p.2 ≤ M2 ∧ m3 ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ M3}

lemma convex_rhex (m1 M1 m2 M2 m3 M3 : ℝ) : Convex ℝ (rhex m1 M1 m2 M2 m3 M3) := by
  intro x hx y hy a b ha hb hab
  simp only [rhex, mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] at hx hy ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hx
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := hy
  have e : ∀ u v w : ℝ, u ≤ v → u ≤ w → u ≤ a * v + b * w := fun u v w h h' => by
    have : u = a * u + b * u := by rw [← add_mul, hab, one_mul]
    nlinarith [mul_le_mul_of_nonneg_left h ha, mul_le_mul_of_nonneg_left h' hb]
  have e' : ∀ u v w : ℝ, v ≤ u → w ≤ u → a * v + b * w ≤ u := fun u v w h h' => by
    have : u = a * u + b * u := by rw [← add_mul, hab, one_mul]
    nlinarith [mul_le_mul_of_nonneg_left h ha, mul_le_mul_of_nonneg_left h' hb]
  refine ⟨e _ _ _ h1 k1, e' _ _ _ h2 k2, e _ _ _ h3 k3, e' _ _ _ h4 k4, ?_, ?_⟩
  · have := e _ _ _ h5 k5; linarith
  · have := e' _ _ _ h6 k6; linarith

lemma measurableSet_rhex (m1 M1 m2 M2 m3 M3 : ℝ) : MeasurableSet (rhex m1 M1 m2 M2 m3 M3) := by
  simp only [rhex, ofPred_and]
  exact (measurableSet_le (by fun_prop) (by fun_prop)).inter
    ((measurableSet_le (by fun_prop) (by fun_prop)).inter
    ((measurableSet_le (by fun_prop) (by fun_prop)).inter
    ((measurableSet_le (by fun_prop) (by fun_prop)).inter
    ((measurableSet_le (by fun_prop) (by fun_prop)).inter
    (measurableSet_le (by fun_prop) (by fun_prop))))))

/-- **Area of a hexagon.** `area ≤ (s² − x² − y² − z²)/2`. -/
lemma volume_rhex_le (m1 M1 m2 M2 m3 M3 : ℝ)
    (g1 : m3 ≥ m1 + m2) (g2 : M3 ≥ M1 + m2) (g3 : M3 ≥ m1 + M2) (g4 : M3 ≤ M1 + M2)
    (g5 : m3 ≤ M1 + m2) (g6 : m3 ≤ m1 + M2) :
    volume (rhex m1 M1 m2 M2 m3 M3) ≤ ENNReal.ofReal (((M3 - m1 - m2) ^ 2 - (M3 - M1 - m2) ^ 2
      - (M3 - m1 - M2) ^ 2 - (m3 - m1 - m2) ^ 2) / 2) := by
  set s := M3 - m1 - m2 with hsdef
  set x := M3 - M1 - m2 with hxdef
  set y := M3 - m1 - M2 with hydef
  set z := m3 - m1 - m2 with hzdef
  have hs : 0 ≤ s := by linarith
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hz : 0 ≤ z := by linarith
  set D := rhex m1 M1 m2 M2 m3 M3
  set T := HullPlane.tri (m1, m2) (m1 + s, m2) (m1, m2 + s)
  set C1 := HullPlane.tri (M1, m2) (M1 + x, m2) (M1, m2 + x)
  set C2 := HullPlane.tri (m1, M2) (m1 + y, M2) (m1, M2 + y)
  set C3 := HullPlane.tri (m1, m2) (m1 + z, m2) (m1, m2 + z)
  -- the three corners lie in their half-planes
  have C1a := HullPlane.tri_halfplane_ge (α := 1) (β := 0) (γ := M1) (a := (M1, m2))
    (b := (M1 + x, m2)) (c := (M1, m2 + x)) (by simp) (by simp; linarith) (by simp)
  have C1b := HullPlane.tri_halfplane_ge (α := 0) (β := 1) (γ := m2) (a := (M1, m2))
    (b := (M1 + x, m2)) (c := (M1, m2 + x)) (by simp) (by simp) (by simp; linarith)
  have C1c := HullPlane.tri_halfplane_le (α := 1) (β := 1) (γ := M3) (a := (M1, m2))
    (b := (M1 + x, m2)) (c := (M1, m2 + x)) (by simp; linarith) (by simp; linarith)
    (by simp; linarith)
  have C2a := HullPlane.tri_halfplane_ge (α := 0) (β := 1) (γ := M2) (a := (m1, M2))
    (b := (m1 + y, M2)) (c := (m1, M2 + y)) (by simp) (by simp) (by simp; linarith)
  have C2b := HullPlane.tri_halfplane_ge (α := 1) (β := 0) (γ := m1) (a := (m1, M2))
    (b := (m1 + y, M2)) (c := (m1, M2 + y)) (by simp) (by simp; linarith) (by simp)
  have C2c := HullPlane.tri_halfplane_le (α := 1) (β := 1) (γ := M3) (a := (m1, M2))
    (b := (m1 + y, M2)) (c := (m1, M2 + y)) (by simp; linarith) (by simp; linarith)
    (by simp; linarith)
  have C2d := HullPlane.tri_halfplane_le (α := 1) (β := 0) (γ := M1) (a := (m1, M2))
    (b := (m1 + y, M2)) (c := (m1, M2 + y)) (by simp; linarith) (by simp; linarith)
    (by simp; linarith)
  have C3a := HullPlane.tri_halfplane_ge (α := 1) (β := 0) (γ := m1) (a := (m1, m2))
    (b := (m1 + z, m2)) (c := (m1, m2 + z)) (by simp) (by simp; linarith) (by simp)
  have C3b := HullPlane.tri_halfplane_ge (α := 0) (β := 1) (γ := m2) (a := (m1, m2))
    (b := (m1 + z, m2)) (c := (m1, m2 + z)) (by simp) (by simp) (by simp; linarith)
  have C3c := HullPlane.tri_halfplane_le (α := 1) (β := 1) (γ := m3) (a := (m1, m2))
    (b := (m1 + z, m2)) (c := (m1, m2 + z)) (by simp; linarith) (by simp; linarith)
    (by simp; linarith)
  have C3d := HullPlane.tri_halfplane_le (α := 1) (β := 0) (γ := M1) (a := (m1, m2))
    (b := (m1 + z, m2)) (c := (m1, m2 + z)) (by simp; linarith) (by simp; linarith)
    (by simp; linarith)
  have C3e := HullPlane.tri_halfplane_le (α := 0) (β := 1) (γ := M2) (a := (m1, m2))
    (b := (m1 + z, m2)) (c := (m1, m2 + z)) (by simp; linarith) (by simp; linarith)
    (by simp; linarith)
  have hsub : D ∪ C1 ∪ C2 ∪ C3 ⊆ T := by
    intro p hp
    apply mem_tri_of hs
    · rcases hp with ((hp | hp) | hp) | hp
      · exact hp.1
      · have := C1a p hp; simp at this; linarith
      · have := C2b p hp; simp at this; linarith
      · have := C3a p hp; simp at this; linarith
    · rcases hp with ((hp | hp) | hp) | hp
      · exact hp.2.2.1
      · have := C1b p hp; simp at this; linarith
      · have := C2a p hp; simp at this; linarith
      · have := C3b p hp; simp at this; linarith
    · rcases hp with ((hp | hp) | hp) | hp
      · have := hp.2.2.2.2.2; linarith
      · have := C1c p hp; simp at this; linarith
      · have := C2c p hp; simp at this; linarith
      · have := C3c p hp; simp at this; linarith
  have n1 : volume (D ∩ C1) = 0 := HullPlane.volume_inter_halfplanes (a := 1) (b := 0) (c := M1)
    (Or.inl one_ne_zero) (fun p hp => by have := hp.2.1; simp; linarith) C1a
  have n2 : volume (D ∩ C2) = 0 := HullPlane.volume_inter_halfplanes (a := 0) (b := 1) (c := M2)
    (Or.inr one_ne_zero) (fun p hp => by have := hp.2.2.2.1; simp; linarith) C2a
  have n3 : volume (D ∩ C3) = 0 := by
    rw [inter_comm]
    exact HullPlane.volume_inter_halfplanes (a := 1) (b := 1) (c := m3)
      (Or.inl one_ne_zero) C3c (fun p hp => by have := hp.2.2.2.2.1; linarith)
  have n12 : volume (C2 ∩ C1) = 0 := HullPlane.volume_inter_halfplanes (a := 1) (b := 0) (c := M1)
    (Or.inl one_ne_zero) C2d C1a
  have n13 : volume (C3 ∩ C1) = 0 := HullPlane.volume_inter_halfplanes (a := 1) (b := 0) (c := M1)
    (Or.inl one_ne_zero) C3d C1a
  have n23 : volume (C3 ∩ C2) = 0 := HullPlane.volume_inter_halfplanes (a := 0) (b := 1) (c := M2)
    (Or.inr one_ne_zero) C3e C2a
  have mC1 := (HullPlane.measurableSet_tri (M1, m2) (M1 + x, m2) (M1, m2 + x)).nullMeasurableSet (μ := volume)
  have mC2 := (HullPlane.measurableSet_tri (m1, M2) (m1 + y, M2) (m1, M2 + y)).nullMeasurableSet (μ := volume)
  have mC3 := (HullPlane.measurableSet_tri (m1, m2) (m1 + z, m2) (m1, m2 + z)).nullMeasurableSet (μ := volume)
  have u1 : volume (D ∪ C1) = volume D + volume C1 := measure_union₀ mC1 n1
  have u2 : volume (D ∪ C1 ∪ C2) = volume (D ∪ C1) + volume C2 := by
    refine measure_union₀ mC2 ?_
    show volume ((D ∪ C1) ∩ C2) = 0
    rw [union_inter_distrib_right]
    exact measure_union_null n2 (by rw [inter_comm]; exact n12)
  have u3 : volume (D ∪ C1 ∪ C2 ∪ C3) = volume (D ∪ C1 ∪ C2) + volume C3 := by
    refine measure_union₀ mC3 ?_
    show volume ((D ∪ C1 ∪ C2) ∩ C3) = 0
    rw [union_inter_distrib_right, union_inter_distrib_right]
    exact measure_union_null (measure_union_null n3 (by rw [inter_comm]; exact n13))
      (by rw [inter_comm]; exact n23)
  have hT := measure_mono (μ := volume) hsub
  rw [u3, u2, u1, volume_tri', volume_tri', volume_tri',
    volume_tri'] at hT
  have hfin : volume D ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (le_trans (by simp only [add_assoc]; exact le_self_add) hT)
  rw [← ENNReal.ofReal_toReal hfin] at hT ⊢
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)] at hT
  have := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hT
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-! ### Steiner's construction -/

lemma ofReal_sum4_le {a b c d e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : a + b + c + d ≤ e) :
    ENNReal.ofReal a + ENNReal.ofReal b + ENNReal.ofReal c + ENNReal.ofReal d ≤ ENNReal.ofReal e := by
  rw [← ENNReal.ofReal_add ha hb, ← ENNReal.ofReal_add (by positivity) hc,
    ← ENNReal.ofReal_add (by positivity) hd]
  exact ENNReal.ofReal_le_ofReal h

/-- **Upper bound.** For every nonempty finite set of cells, the hull of its region has area at
most `N̂ + L(Q̂)/6`, where `N̂` is the number of lattice points of the hexagonal hull. -/
theorem hull_le_hexHull (S : Finset Cell) (hS : S.Nonempty) :
    volume (convexHull ℝ (region S)) ≤
      ENNReal.ofReal ((hexHull S).card + (latPerim S : ℝ) / 6) := by
  classical
  -- the bounds of `S`
  set m1 := lo S Prod.fst; set M1 := hi S Prod.fst
  set m2 := lo S Prod.snd; set M2 := hi S Prod.snd
  set m3 := lo S (fun c => c.1 + c.2); set M3 := hi S (fun c => c.1 + c.2)
  have bnd : ∀ c ∈ S, m1 ≤ c.1 ∧ c.1 ≤ M1 ∧ m2 ≤ c.2 ∧ c.2 ≤ M2 ∧ m3 ≤ c.1 + c.2 ∧
      c.1 + c.2 ≤ M3 :=
    fun c hc => ⟨lo_le hc _, le_hi hc _, lo_le hc _, le_hi hc _, lo_le hc (fun c => c.1 + c.2),
      le_hi hc (fun c => c.1 + c.2)⟩
  obtain ⟨a1, ha1, ea1⟩ := exists_lo hS Prod.fst
  obtain ⟨b1, hb1, eb1⟩ := exists_hi hS Prod.fst
  obtain ⟨a2, ha2, ea2⟩ := exists_lo hS Prod.snd
  obtain ⟨b2, hb2, eb2⟩ := exists_hi hS Prod.snd
  obtain ⟨a3, ha3, ea3⟩ := exists_lo hS (fun c => c.1 + c.2)
  obtain ⟨b3, hb3, eb3⟩ := exists_hi hS (fun c => c.1 + c.2)
  have f1 := bnd a1 ha1; have f2 := bnd b1 hb1; have f3 := bnd a2 ha2
  have f4 := bnd b2 hb2; have f5 := bnd a3 ha3; have f6 := bnd b3 hb3
  have q1 : m3 ≥ m1 + m2 := by omega
  have q2 : M3 ≥ M1 + m2 := by omega
  have q3 : M3 ≥ m1 + M2 := by omega
  have q4 : M3 ≤ M1 + M2 := by omega
  have q5 : m3 ≤ M1 + m2 := by omega
  have q6 : m3 ≤ m1 + M2 := by omega
  have q7 : m1 ≤ M1 := by omega
  have q8 : m2 ≤ M2 := by omega
  -- the number of lattice points of the hexagonal hull
  have hN := card_hexSet m1 M1 m2 M2 m3 M3 q1 q2 q3 q4 q5 q6 q7 q8
  have hL : latPerim S = (M1 - m1) + (M2 - m2) + (M3 - m3) := rfl
  -- the centres
  set C : Set (ℝ × ℝ) := (fun c => toPlane c) '' (S : Set Cell) with hC
  have hCf : C.Finite := (S.finite_toSet).image _
  have hCD : convexHull ℝ C ⊆ rhex m1 M1 m2 M2 m3 M3 := by
    apply convexHull_min _ (convex_rhex _ _ _ _ _ _)
    rintro _ ⟨c, hc, rfl⟩
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := bnd c hc
    simp only [rhex, mem_ofPred_eq, toPlane_fst, toPlane_snd]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact_mod_cast (by assumption)
  have hvolC := (measure_mono (μ := volume) hCD).trans
    (volume_rhex_le (m1 : ℝ) M1 m2 M2 m3 M3 (by exact_mod_cast q1) (by exact_mod_cast q2)
      (by exact_mod_cast q3) (by exact_mod_cast q4) (by exact_mod_cast q5) (by exact_mod_cast q6))
  -- Steiner: the hull is `conv (C + z₀) + [0,g₁] + [0,g₂] + [0,g₃]`
  set F0 : Set (ℝ × ℝ) := C + {z0}
  have hF0 : F0.Finite := hCf.add (finite_singleton _)
  set F1 := F0 + {0, g1}
  have hF1 : F1.Finite := hF0.add (toFinite _)
  set F2 := F1 + {0, g2}
  have hF2 : F2.Finite := hF1.add (toFinite _)
  have hK : convexHull ℝ (region S) = convexHull ℝ F2 + segment ℝ 0 g3 := by
    rw [convexHull_region, hexagon_eq_zonotope, ← hC]
    simp only [F2, F1, F0, ← convexHull_add_pair]
    rw [convexHull_add, convexHull_singleton]
    simp only [add_assoc]
  have hvol0 : volume (convexHull ℝ F0) = volume (convexHull ℝ C) := by
    rw [convexHull_add, convexHull_singleton, volume_add_singleton]
  -- bounds for the three determinants
  have dC1 : ∀ c : Cell, det2 g1 (toPlane c + z0) = ((c.2 + (c.1 + c.2) : ℤ) - 1 : ℝ) / 3 := by
    intro c; simp only [det2, g1, z0, Prod.fst_add, Prod.snd_add, toPlane_fst, toPlane_snd]
    push_cast; ring
  have dC2 : ∀ c : Cell, det2 g2 (toPlane c + z0) = ((c.2 - c.1 : ℤ) : ℝ) / 3 := by
    intro c; simp only [det2, g2, z0, Prod.fst_add, Prod.snd_add, toPlane_fst, toPlane_snd]
    push_cast; ring
  have dC3 : ∀ c : Cell, det2 g3 (toPlane c + z0) = (1 - ((c.1 + (c.1 + c.2) : ℤ) : ℝ)) / 3 := by
    intro c; simp only [det2, g3, z0, Prod.fst_add, Prod.snd_add, toPlane_fst, toPlane_snd]
    push_cast; ring
  have b0 : ∀ p ∈ F0, ((m2 + m3 : ℤ) - 1 : ℝ) / 3 ≤ det2 g1 p ∧
      det2 g1 p ≤ ((M2 + M3 : ℤ) - 1 : ℝ) / 3 := by
    rintro _ ⟨_, ⟨c, hc, rfl⟩, _, rfl, rfl⟩
    rw [dC1]
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := bnd c hc
    have l : ((m2 + m3 : ℤ) : ℝ) ≤ ((c.2 + (c.1 + c.2) : ℤ) : ℝ) := by exact_mod_cast (by omega)
    have u : ((c.2 + (c.1 + c.2) : ℤ) : ℝ) ≤ ((M2 + M3 : ℤ) : ℝ) := by exact_mod_cast (by omega)
    constructor <;> linarith
  have b1' : ∀ p ∈ F0, ((m2 - M1 : ℤ) : ℝ) / 3 ≤ det2 g2 p ∧ det2 g2 p ≤ ((M2 - m1 : ℤ) : ℝ) / 3 := by
    rintro _ ⟨_, ⟨c, hc, rfl⟩, _, rfl, rfl⟩
    rw [dC2]
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := bnd c hc
    have l : ((m2 - M1 : ℤ) : ℝ) ≤ ((c.2 - c.1 : ℤ) : ℝ) := by exact_mod_cast (by omega)
    have u : ((c.2 - c.1 : ℤ) : ℝ) ≤ ((M2 - m1 : ℤ) : ℝ) := by exact_mod_cast (by omega)
    constructor <;> linarith
  have b2' : ∀ p ∈ F0, (1 - ((M1 + M3 : ℤ) : ℝ)) / 3 ≤ det2 g3 p ∧
      det2 g3 p ≤ (1 - ((m1 + m3 : ℤ) : ℝ)) / 3 := by
    rintro _ ⟨_, ⟨c, hc, rfl⟩, _, rfl, rfl⟩
    rw [dC3]
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := bnd c hc
    have l : ((m1 + m3 : ℤ) : ℝ) ≤ ((c.1 + (c.1 + c.2) : ℤ) : ℝ) := by exact_mod_cast (by omega)
    have u : ((c.1 + (c.1 + c.2) : ℤ) : ℝ) ≤ ((M1 + M3 : ℤ) : ℝ) := by exact_mod_cast (by omega)
    constructor <;> linarith
  have d21 : det2 g2 g1 = -1/3 := by simp [det2, g1, g2]; norm_num
  have d31 : det2 g3 g1 = -1/3 := by simp [det2, g1, g3]; norm_num
  have d32 : det2 g3 g2 = -1/3 := by simp [det2, g2, g3]; norm_num
  have b1 := det_bounds_add_pair b1' (u := g1) (by rw [d21]; norm_num)
  have b2 := det_bounds_add_pair (det_bounds_add_pair b2' (u := g1) (by rw [d31]; norm_num))
    (u := g2) (by rw [d32]; norm_num)
  rw [d21] at b1
  rw [d31, d32] at b2
  have s1 := volume_add_segment_le hF0 (by simp [g1, Prod.ext_iff]) b0
  have s2 := volume_add_segment_le hF1 (by simp [g2, Prod.ext_iff]) b1
  have s3 := volume_add_segment_le hF2 (by simp [g3, Prod.ext_iff]) b2
  rw [convexHull_add_pair] at s1 s2
  rw [hK]
  refine (s3.trans (add_le_add (s2.trans (add_le_add (s1.trans (add_le_add (hvol0.le.trans hvolC)
    le_rfl)) le_rfl)) le_rfl)).trans ?_
  have Q1 : (m3 : ℝ) ≥ m1 + m2 := by exact_mod_cast q1
  have Q2 : (M3 : ℝ) ≥ M1 + m2 := by exact_mod_cast q2
  have Q3 : (M3 : ℝ) ≥ m1 + M2 := by exact_mod_cast q3
  have Q4 : (M3 : ℝ) ≤ M1 + M2 := by exact_mod_cast q4
  have Q5 : (m3 : ℝ) ≤ M1 + m2 := by exact_mod_cast q5
  have Q6 : (m3 : ℝ) ≤ m1 + M2 := by exact_mod_cast q6
  have hN' : (2 * ((hexHull S).card : ℝ)) = (((M3 - m1 - m2 + 1) * (M3 - m1 - m2 + 2)
      - (M3 - M1 - m2) * (M3 - M1 - m2 + 1) - (M3 - m1 - M2) * (M3 - m1 - M2 + 1)
      - (m3 - m1 - m2) * (m3 - m1 - m2 + 1) : ℤ) : ℝ) := by
    rw [← hN]; push_cast; rfl
  have hL' : (latPerim S : ℝ) = (((M1 - m1) + (M2 - m2) + (M3 - m3) : ℤ) : ℝ) := by rw [hL]
  push_cast at hN' hL'
  refine ofReal_sum4_le ?_ ?_ ?_ ?_ ?_
  · have hx : (0 : ℝ) ≤ M3 - M1 - m2 := by linarith
    have hy : (0 : ℝ) ≤ M3 - m1 - M2 := by linarith
    have hz : (0 : ℝ) ≤ m3 - m1 - m2 := by linarith
    have h1 : (M3 - M1 - m2 : ℝ) + (M3 - m1 - M2) ≤ M3 - m1 - m2 := by linarith
    have h2 : (M3 - m1 - M2 : ℝ) + (m3 - m1 - m2) ≤ M3 - m1 - m2 := by linarith
    have h3 : (M3 - M1 - m2 : ℝ) + (m3 - m1 - m2) ≤ M3 - m1 - m2 := by linarith
    nlinarith [mul_nonneg hx hy, mul_nonneg hy hz, mul_nonneg hx hz, mul_nonneg hz (by linarith : (0:ℝ) ≤ M3 - m1 - m2 - (M3 - M1 - m2) - (m3 - m1 - m2))]
  · push_cast; linarith
  · push_cast; linarith
  · push_cast; linarith
  · rw [hL']
    push_cast
    nlinarith [hN']

/-! ### Lattice hexagons -/

lemma isLatticeHex_iff {S : Finset Cell} :
    IsLatticeHex S ↔ ∃ m1 M1 m2 M2 m3 M3 : ℤ, S.Nonempty ∧ S = hexSet m1 M1 m2 M2 m3 M3 := by
  constructor
  · rintro ⟨hne, h⟩; exact ⟨_, _, _, _, _, _, hne, h.symm⟩
  · rintro ⟨m1, M1, m2, M2, m3, M3, hne, rfl⟩
    refine ⟨hne, Finset.Subset.antisymm ?_ (subset_hexHull _)⟩
    intro c hc
    obtain ⟨d, hd⟩ := hne
    rw [hexHull, mem_hexSet] at hc
    rw [mem_hexSet]
    have bnd : ∀ e ∈ hexSet m1 M1 m2 M2 m3 M3, m1 ≤ e.1 ∧ e.1 ≤ M1 ∧ m2 ≤ e.2 ∧ e.2 ≤ M2 ∧
        m3 ≤ e.1 + e.2 ∧ e.1 + e.2 ≤ M3 := fun e he => mem_hexSet.mp he
    obtain ⟨a1, ha1, ea1⟩ := exists_lo ⟨d, hd⟩ (S := hexSet m1 M1 m2 M2 m3 M3) Prod.fst
    obtain ⟨b1, hb1, eb1⟩ := exists_hi ⟨d, hd⟩ (S := hexSet m1 M1 m2 M2 m3 M3) Prod.fst
    obtain ⟨a2, ha2, ea2⟩ := exists_lo ⟨d, hd⟩ (S := hexSet m1 M1 m2 M2 m3 M3) Prod.snd
    obtain ⟨b2, hb2, eb2⟩ := exists_hi ⟨d, hd⟩ (S := hexSet m1 M1 m2 M2 m3 M3) Prod.snd
    obtain ⟨a3, ha3, ea3⟩ := exists_lo ⟨d, hd⟩ (S := hexSet m1 M1 m2 M2 m3 M3) (fun c => c.1 + c.2)
    obtain ⟨b3, hb3, eb3⟩ := exists_hi ⟨d, hd⟩ (S := hexSet m1 M1 m2 M2 m3 M3) (fun c => c.1 + c.2)
    have := bnd a1 ha1; have := bnd b1 hb1; have := bnd a2 ha2; have := bnd b2 hb2
    have := bnd a3 ha3; have := bnd b3 hb3
    omega

/-- Lattice hexagons are connected: every cell is joined to the first cell of the lowest row. -/
theorem isPolyhex_of_latticeHex {S : Finset Cell} (hS : IsLatticeHex S) : IsPolyhex S := by
  classical
  obtain ⟨m1, M1, m2, M2, m3, M3, hne, rfl⟩ := isLatticeHex_iff.mp hS
  set H := hexSet m1 M1 m2 M2 m3 M3
  refine ⟨hne, ?_⟩
  have adj : ∀ a b (ha : a ∈ H) (hb : b ∈ H), b - a ∈ units →
      (hexGraph.induce (H : Set Cell)).Adj ⟨a, ha⟩ ⟨b, hb⟩ := fun a b _ _ h => h
  -- the cell of the lowest row (`c₁ + c₂` smallest) with smallest `c₁`
  obtain ⟨d, hd⟩ := hne
  have hrow : (H.filter fun c => c.1 + c.2 = lo H (fun c => c.1 + c.2)).Nonempty := by
    obtain ⟨c, hc, e⟩ := exists_lo ⟨d, hd⟩ (S := H) (fun c => c.1 + c.2)
    exact ⟨c, by simp [hc, e]⟩
  obtain ⟨b0, hb0, hmin⟩ := Finset.exists_min_image _ Prod.fst hrow
  simp only [Finset.mem_filter] at hb0
  set μ := lo H (fun c => c.1 + c.2)
  have hμ : ∀ c ∈ H, μ ≤ c.1 + c.2 := fun c hc => lo_le hc (fun c => c.1 + c.2)
  -- every cell of the lowest row is reachable from `b0`
  have row : ∀ k : ℕ, ∀ c (hc : c ∈ H), c.1 + c.2 = μ → c.1 = b0.1 + k →
      (hexGraph.induce (H : Set Cell)).Reachable ⟨b0, hb0.1⟩ ⟨c, hc⟩ := by
    intro k
    induction k with
    | zero =>
      intro c hc h1 h2
      have : c = b0 := by ext <;> simp at h2 <;> omega
      subst this; rfl
    | succ k ih =>
      intro c hc h1 h2
      set c' : Cell := c + (-1, 1)
      have hc' : c' ∈ H := by
        have := mem_hexSet.mp hc
        have hb := mem_hexSet.mp hb0.1
        rw [mem_hexSet]; simp only [c', Prod.fst_add, Prod.snd_add]; omega
      have r := ih c' hc' (by simp only [c', Prod.fst_add, Prod.snd_add]; omega)
        (by simp only [c', Prod.fst_add, Prod.snd_add]; push_cast at h2; omega)
      refine r.trans (SimpleGraph.Adj.reachable (adj _ _ hc' hc ?_))
      simp [c', units]
  -- every cell is reachable, by induction on the height of its row
  have up : ∀ k : ℕ, ∀ c (hc : c ∈ H), c.1 + c.2 = μ + k →
      (hexGraph.induce (H : Set Cell)).Reachable ⟨b0, hb0.1⟩ ⟨c, hc⟩ := by
    intro k
    induction k with
    | zero =>
      intro c hc h
      have hge := hmin c (by simp [hc]; push_cast at h; omega)
      exact row (c.1 - b0.1).toNat c hc (by push_cast at h; omega) (by omega)
    | succ k ih =>
      intro c hc h
      have hcm := mem_hexSet.mp hc
      by_cases h1 : m1 < c.1
      · set c' : Cell := c + (-1, 0)
        have hc' : c' ∈ H := by
          rw [mem_hexSet]; simp only [c', Prod.fst_add, Prod.snd_add]
          have := hμ c hc
          obtain ⟨e, he, ee⟩ := exists_lo ⟨d, hd⟩ (S := H) (fun c => c.1 + c.2)
          have := mem_hexSet.mp he
          push_cast at h; omega
        refine (ih c' hc' (by simp only [c', Prod.fst_add, Prod.snd_add]; push_cast at h ⊢; omega)).trans
          (SimpleGraph.Adj.reachable (adj _ _ hc' hc ?_))
        simp [c', units]
      · have h2 : m2 < c.2 := by
          obtain ⟨e, he, ee⟩ := exists_lo ⟨d, hd⟩ (S := H) (fun c => c.1 + c.2)
          have := mem_hexSet.mp he
          push_cast at h; omega
        set c' : Cell := c + (0, -1)
        have hc' : c' ∈ H := by
          rw [mem_hexSet]; simp only [c', Prod.fst_add, Prod.snd_add]
          obtain ⟨e, he, ee⟩ := exists_lo ⟨d, hd⟩ (S := H) (fun c => c.1 + c.2)
          have := mem_hexSet.mp he
          push_cast at h; omega
        refine (ih c' hc' (by simp only [c', Prod.fst_add, Prod.snd_add]; push_cast at h ⊢; omega)).trans
          (SimpleGraph.Adj.reachable (adj _ _ hc' hc ?_))
        simp [c', units]
  have all : ∀ x : (H : Set Cell), (hexGraph.induce (H : Set Cell)).Reachable ⟨b0, hb0.1⟩ x := by
    rintro ⟨c, hc⟩
    exact up (c.1 + c.2 - μ).toNat c hc (by have := hμ c hc; omega)
  have : Nonempty (H : Set Cell) := ⟨⟨b0, hb0.1⟩⟩
  exact ⟨fun x y => (all x).symm.trans (all y)⟩

/-- **Lattice hexagons attain the bound.** A lattice hexagon with `n` cells and lattice perimeter
`L` has hull area exactly `n + L/6`. -/
theorem latticeHex_hull {S : Finset Cell} (hS : IsLatticeHex S) :
    volume (convexHull ℝ (region S)) = ENNReal.ofReal (S.card + (latPerim S : ℝ) / 6) := by
  apply le_antisymm
  · have := hull_le_hexHull S hS.1
    rwa [hS.2] at this
  · exact theoremA_width S (isPolyhex_of_latticeHex hS)

/-! ### Source's Corollary in case (a) for `n ≤ 120` -/

lemma hexSet_bounds (m1 M1 m2 M2 m3 M3 : ℤ)
    (q1 : m3 ≥ m1 + m2) (q2 : M3 ≥ M1 + m2) (q3 : M3 ≥ m1 + M2) (q4 : M3 ≤ M1 + M2)
    (q5 : m3 ≤ M1 + m2) (q6 : m3 ≤ m1 + M2) (q7 : m1 ≤ M1) (q8 : m2 ≤ M2) :
    (hexSet m1 M1 m2 M2 m3 M3).Nonempty ∧
      latPerim (hexSet m1 M1 m2 M2 m3 M3) = (M1 - m1) + (M2 - m2) + (M3 - m3) := by
  set H := hexSet m1 M1 m2 M2 m3 M3
  have w1 : ((M1, m2) : Cell) ∈ H := by rw [mem_hexSet]; simp only; omega
  have w2 : ((m1, M2) : Cell) ∈ H := by rw [mem_hexSet]; simp only; omega
  have w3 : ((M1, M3 - M1) : Cell) ∈ H := by rw [mem_hexSet]; simp only; omega
  have w4 : ((m1, m3 - m1) : Cell) ∈ H := by rw [mem_hexSet]; simp only; omega
  refine ⟨⟨_, w1⟩, ?_⟩
  have bnd : ∀ c ∈ H, m1 ≤ c.1 ∧ c.1 ≤ M1 ∧ m2 ≤ c.2 ∧ c.2 ≤ M2 ∧ m3 ≤ c.1 + c.2 ∧
      c.1 + c.2 ≤ M3 := fun c hc => mem_hexSet.mp hc
  obtain ⟨a1, ha1, ea1⟩ := exists_lo ⟨_, w1⟩ (S := H) Prod.fst
  obtain ⟨b1, hb1, eb1⟩ := exists_hi ⟨_, w1⟩ (S := H) Prod.fst
  obtain ⟨a2, ha2, ea2⟩ := exists_lo ⟨_, w1⟩ (S := H) Prod.snd
  obtain ⟨b2, hb2, eb2⟩ := exists_hi ⟨_, w1⟩ (S := H) Prod.snd
  obtain ⟨a3, ha3, ea3⟩ := exists_lo ⟨_, w1⟩ (S := H) (fun c => c.1 + c.2)
  obtain ⟨b3, hb3, eb3⟩ := exists_hi ⟨_, w1⟩ (S := H) (fun c => c.1 + c.2)
  have := bnd a1 ha1; have := bnd b1 hb1; have := bnd a2 ha2; have := bnd b2 hb2
  have := bnd a3 ha3; have := bnd b3 hb3
  have l1 := lo_le w2 Prod.fst; have l2 := le_hi w1 Prod.fst
  have l3 := lo_le w1 Prod.snd; have l4 := le_hi w2 Prod.snd
  have l5 := lo_le w4 (fun c => c.1 + c.2); have l6 := le_hi w3 (fun c => c.1 + c.2)
  simp only at l1 l2 l3 l4 l5 l6
  simp only [latPerim, wid]
  omega

/-- Lattice hexagons with `n` cells and lattice perimeter `λ(n)`, for `n = 1, …, 120`, as
parameters `(s, x, y, z)`: the triangle of side `s` with corners `x, y, z` cut off. -/
def witList : List (ℤ × ℤ × ℤ × ℤ) := [(0, 0, 0, 0), (1, 0, 0, 1), (1, 0, 0, 0), (2, 0, 1, 1), (2, 0, 0, 1), (2, 0, 0, 0), (3, 1, 1, 1), (3, 0, 1, 1), (3, 0, 0, 1), (4, 1, 1, 2), (4, 0, 1, 2), (4, 1, 1, 1), (4, 0, 1, 1), (5, 1, 2, 2), (5, 0, 2, 2), (5, 1, 1, 2), (5, 0, 1, 2), (5, 1, 1, 1), (6, 2, 2, 2), (6, 1, 1, 3), (6, 1, 2, 2), (6, 0, 2, 2), (6, 1, 1, 2), (7, 2, 2, 3), (6, 1, 1, 1), (7, 1, 2, 3), (7, 2, 2, 2), (7, 1, 1, 3), (7, 1, 2, 2), (8, 2, 3, 3), (7, 1, 1, 2), (8, 1, 3, 3), (8, 2, 2, 3), (9, 1, 4, 4), (8, 1, 2, 3), (8, 2, 2, 2), (9, 3, 3, 3), (8, 1, 2, 2), (9, 2, 2, 4), (9, 2, 3, 3), (9, 1, 2, 4), (9, 1, 3, 3), (9, 2, 2, 3), (10, 3, 3, 4), (9, 1, 2, 3), (9, 2, 2, 2), (10, 2, 3, 4), (10, 3, 3, 3), (10, 1, 3, 4), (10, 2, 2, 4), (10, 2, 3, 3), (11, 3, 4, 4), (10, 1, 3, 3), (10, 2, 2, 3), (11, 2, 4, 4), (11, 3, 3, 4), (10, 2, 2, 2), (12, 2, 5, 5), (11, 2, 3, 4), (11, 3, 3, 3), (12, 4, 4, 4), (11, 2, 2, 4), (11, 2, 3, 3), (12, 3, 3, 5), (12, 3, 4, 4), (11, 2, 2, 3), (12, 2, 3, 5), (12, 2, 4, 4), (12, 3, 3, 4), (13, 4, 4, 5), (13, 2, 4, 6), (12, 2, 3, 4), (12, 3, 3, 3), (13, 3, 4, 5), (13, 4, 4, 4), (12, 2, 3, 3), (13, 2, 4, 5), (13, 3, 3, 5), (13, 3, 4, 4), (14, 4, 5, 5), (13, 2, 3, 5), (13, 2, 4, 4), (13, 3, 3, 4), (14, 3, 5, 5), (14, 4, 4, 5), (13, 2, 3, 4), (13, 3, 3, 3), (15, 3, 6, 6), (14, 3, 4, 5), (14, 4, 4, 4), (15, 5, 5, 5), (14, 2, 4, 5), (14, 3, 3, 5), (14, 3, 4, 4), (15, 4, 4, 6), (15, 4, 5, 5), (14, 2, 4, 4), (14, 3, 3, 4), (15, 3, 4, 6), (15, 3, 5, 5), (15, 4, 4, 5), (16, 5, 5, 6), (15, 2, 5, 5), (16, 3, 5, 7), (15, 3, 4, 5), (15, 4, 4, 4), (16, 4, 5, 6), (16, 5, 5, 5), (15, 3, 3, 5), (15, 3, 4, 4), (16, 3, 5, 6), (16, 4, 4, 6), (16, 4, 5, 5), (17, 5, 6, 6), (17, 4, 4, 8), (16, 3, 4, 6), (16, 3, 5, 5), (16, 4, 4, 5), (17, 4, 6, 6), (17, 5, 5, 6)]

/-- The finite check of the witnesses (kernel reduction). -/
lemma wit_check : ∀ n ∈ List.range 120,
    let w := witList.getD n (0, 0, 0, 0)
    0 ≤ w.2.1 ∧ 0 ≤ w.2.2.1 ∧ 0 ≤ w.2.2.2 ∧ w.2.1 + w.2.2.1 ≤ w.1 ∧ w.2.2.1 + w.2.2.2 ≤ w.1 ∧
      w.2.1 + w.2.2.2 ≤ w.1 ∧
      2 * ((n + 1 : ℕ) : ℤ) = (w.1 + 1) * (w.1 + 2) - w.2.1 * (w.2.1 + 1) -
        w.2.2.1 * (w.2.2.1 + 1) - w.2.2.2 * (w.2.2.2 + 1) ∧
      3 * w.1 - w.2.1 - w.2.2.1 - w.2.2.2 = (Item39.lam (n + 1) : ℤ) := by
  decide +kernel

/-- **Source's Corollary (a) for `n ≤ 120`.** For `1 ≤ n ≤ 120` the minimum hull area of a
polyhex with `n` cells is exactly `n + λ(n)/6`, and it is attained by a lattice hexagon. -/
theorem min_hull_le_120 (n : ℕ) (hn1 : 1 ≤ n) (hn : n ≤ 120) :
    (∀ S : Finset Cell, IsPolyhex S → S.card = n →
      ENNReal.ofReal (n + (Item39.lam n : ℝ) / 6) ≤ volume (convexHull ℝ (region S))) ∧
    ∃ S : Finset Cell, IsPolyhex S ∧ IsLatticeHex S ∧ S.card = n ∧
      volume (convexHull ℝ (region S)) = ENNReal.ofReal (n + (Item39.lam n : ℝ) / 6) := by
  refine ⟨fun S hS hc => ?_, ?_⟩
  · have := theoremA S hS; rwa [hc] at this
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hw := wit_check k (List.mem_range.mpr (by omega))
  set w := witList.getD k (0, 0, 0, 0)
  obtain ⟨s, x, y, z⟩ := w
  simp only at hw
  obtain ⟨hx, hy, hz, h1, h2, h3, hN, hL⟩ := hw
  have hb := hexSet_bounds 0 (s - x) 0 (s - y) z s (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
  have hc := card_hexSet 0 (s - x) 0 (s - y) z s (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
  set S := hexSet 0 (s - x) 0 (s - y) z s
  have hLat : IsLatticeHex S := isLatticeHex_iff.mpr ⟨_, _, _, _, _, _, hb.1, rfl⟩
  have hcard : S.card = k + 1 := by
    have : (2 * (S.card : ℤ)) = 2 * ((k + 1 : ℕ) : ℤ) := by rw [hc, hN]; ring
    omega
  have hper : latPerim S = Item39.lam (k + 1) := by rw [hb.2, ← hL]; ring
  refine ⟨S, isPolyhex_of_latticeHex hLat, hLat, hcard, ?_⟩
  rw [latticeHex_hull hLat, hcard, hper]
  push_cast; rfl

end DiscreteGeometry.Item25
