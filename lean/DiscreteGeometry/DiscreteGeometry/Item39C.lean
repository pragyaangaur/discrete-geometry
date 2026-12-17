import DiscreteGeometry.Item25Conv
import DiscreteGeometry.Item39

/-!
# Item 39: Theorem C for `n ≤ 40`, counted up to translation

A polyhex with `n` cells is a minimiser when its hull has area `n + λ(n)/6`, which is the least
possible value by Theorem A (item 25). Translations act freely on polyhexes, and each orbit has
exactly one member whose least first coordinate and least second coordinate are both `0`. So the
number of minimisers up to translation is the number of minimisers in this normal form.

By `theoremA_eq_iff` a minimiser is a lattice hexagon with lattice perimeter `λ(n)`. A normalised
lattice hexagon is `hexSet 0 (s - x) 0 (s - y) z s` for unique integers `s, x, y, z ≥ 0` with
`x + y, y + z, z + x ≤ s` (the triangle of side `s + 1` with corners `x, y, z` cut off). So the
minimisers in normal form correspond to the tuples in `params n`, and `minimisers_count` proves
that for `1 ≤ n ≤ 40` their number is the entry of Source's table `transTab`. The count of tuples is
a finite check by kernel reduction.

The count up to all symmetries (the column `symTab`) is not formalised here.
-/

namespace DiscreteGeometry.Item39C

open DiscreteGeometry.Item25 Polyhex MeasureTheory

/-- The hexagon with parameters `(s, x, y, z)`, in normal form. -/
def hexOf (p : ℤ × ℤ × ℤ × ℤ) : Finset Cell :=
  hexSet 0 (p.1 - p.2.1) 0 (p.1 - p.2.2.1) p.2.2.2 p.1

/-- The conditions on a parameter tuple, for `n` cells and lattice perimeter `L`. -/
def Good (n : ℕ) (L : ℤ) (p : ℤ × ℤ × ℤ × ℤ) : Prop :=
  0 ≤ p.2.1 ∧ 0 ≤ p.2.2.1 ∧ 0 ≤ p.2.2.2 ∧ p.2.1 + p.2.2.1 ≤ p.1 ∧ p.2.2.1 + p.2.2.2 ≤ p.1 ∧
    p.2.1 + p.2.2.2 ≤ p.1 ∧ 3 * p.1 - p.2.1 - p.2.2.1 - p.2.2.2 = L ∧
    (p.1 + 1) * (p.1 + 2) - p.2.1 * (p.2.1 + 1) - p.2.2.1 * (p.2.2.1 + 1) -
      p.2.2.2 * (p.2.2.2 + 1) = 2 * (n : ℤ)

instance (n : ℕ) (L : ℤ) (p : ℤ × ℤ × ℤ × ℤ) : Decidable (Good n L p) := by
  unfold Good; infer_instance

/-- The last parameter `z` is fixed by the perimeter `3s − x − y − z = λ(n)`. -/
def ext (n : ℕ) (q : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ × ℤ :=
  (q.1, q.2.1, q.2.2, 3 * q.1 - q.2.1 - q.2.2 - Item39.lam n)

/-- The parameter tuples for `n` cells and lattice perimeter `λ(n)`. -/
def params (n : ℕ) : Finset (ℤ × ℤ × ℤ × ℤ) :=
  let B := Finset.Icc (0 : ℤ) (Item39.lam n)
  ((B ×ˢ B ×ˢ B).filter fun q => Good n (Item39.lam n) (ext n q)).image (ext n)

lemma mem_params {n : ℕ} {p : ℤ × ℤ × ℤ × ℤ} :
    p ∈ params n ↔ (0 ≤ p.1 ∧ p.1 ≤ Item39.lam n) ∧ p.2.1 ≤ Item39.lam n ∧
      p.2.2.1 ≤ Item39.lam n ∧ Good n (Item39.lam n) p := by
  obtain ⟨s, x, y, z⟩ := p
  simp only [params, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨s', x', y'⟩, ⟨⟨h1, h2, h3⟩, hg⟩, he⟩
    simp only [ext, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl, rfl⟩ := he
    exact ⟨h1, h2.2, h3.2, hg⟩
  · rintro ⟨h1, h2, h3, hg⟩
    have hz : z = 3 * s - x - y - Item39.lam n := by have := hg.2.2.2.2.2.2.1; simp only at this; omega
    refine ⟨(s, x, y), ⟨⟨h1, ⟨hg.1, h2⟩, ⟨hg.2.1, h3⟩⟩, ?_⟩, ?_⟩
    · simp only [ext]; rw [← hz]; exact hg
    · simp only [ext, hz]

/-- The bounds of a hexagon given by tight parameters are the parameters. -/
lemma hexSet_lohi (m1 M1 m2 M2 m3 M3 : ℤ)
    (q1 : m3 ≥ m1 + m2) (q2 : M3 ≥ M1 + m2) (q3 : M3 ≥ m1 + M2) (q4 : M3 ≤ M1 + M2)
    (q5 : m3 ≤ M1 + m2) (q6 : m3 ≤ m1 + M2) (q7 : m1 ≤ M1) (q8 : m2 ≤ M2) :
    let H := hexSet m1 M1 m2 M2 m3 M3
    lo H Prod.fst = m1 ∧ hi H Prod.fst = M1 ∧ lo H Prod.snd = m2 ∧ hi H Prod.snd = M2 ∧
      lo H (fun c => c.1 + c.2) = m3 ∧ hi H (fun c => c.1 + c.2) = M3 := by
  intro H
  have w1 : ((M1, m2) : Cell) ∈ H := by rw [mem_hexSet]; simp only; omega
  have w2 : ((m1, M2) : Cell) ∈ H := by rw [mem_hexSet]; simp only; omega
  have w3 : ((M1, M3 - M1) : Cell) ∈ H := by rw [mem_hexSet]; simp only; omega
  have w4 : ((m1, m3 - m1) : Cell) ∈ H := by rw [mem_hexSet]; simp only; omega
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
  simp only at l1 l2 l3 l4 l5 l6 ea1 eb1 ea2 eb2 ea3 eb3
  omega

lemma good_tight {n : ℕ} {L : ℤ} {p : ℤ × ℤ × ℤ × ℤ} (hp : Good n L p) :
    (hexOf p).Nonempty ∧ lo (hexOf p) Prod.fst = 0 ∧ hi (hexOf p) Prod.fst = p.1 - p.2.1 ∧
      lo (hexOf p) Prod.snd = 0 ∧ hi (hexOf p) Prod.snd = p.1 - p.2.2.1 ∧
      lo (hexOf p) (fun c => c.1 + c.2) = p.2.2.2 ∧ hi (hexOf p) (fun c => c.1 + c.2) = p.1 ∧
      (hexOf p).card = n ∧ latPerim (hexOf p) = L := by
  obtain ⟨s, x, y, z⟩ := p
  obtain ⟨hx, hy, hz, h1, h2, h3, hL, hN⟩ := hp
  simp only at hx hy hz h1 h2 h3 hL hN ⊢
  have hb := hexSet_bounds 0 (s - x) 0 (s - y) z s (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
  have hl := hexSet_lohi 0 (s - x) 0 (s - y) z s (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
  have hc := card_hexSet 0 (s - x) 0 (s - y) z s (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
  refine ⟨hb.1, hl.1, hl.2.1, hl.2.2.1, hl.2.2.2.1, hl.2.2.2.2.1, hl.2.2.2.2.2, ?_, ?_⟩
  · have : 2 * ((hexOf (s, x, y, z)).card : ℤ) = 2 * (n : ℤ) := by
      simp only [hexOf]; rw [hc, ← hN]; ring
    omega
  · simp only [hexOf]; rw [hb.2, ← hL]; ring

/-- The minimisers with `n` cells in normal form. -/
def Minimisers (n : ℕ) : Set (Finset Cell) :=
  {S | IsPolyhex S ∧ S.card = n ∧
    volume (convexHull ℝ (region S)) = ENNReal.ofReal (n + (Item39.lam n : ℝ) / 6) ∧
    lo S Prod.fst = 0 ∧ lo S Prod.snd = 0}

/-- **The minimisers in normal form are the hexagons `hexOf p` for `p` in `params n`.** -/
theorem minimisers_eq (n : ℕ) : Minimisers n = (params n).image hexOf := by
  ext S
  simp only [Minimisers, Set.mem_setOf_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe,
    mem_params]
  constructor
  · rintro ⟨hS, hn, hv, h1, h2⟩
    rw [← hn] at hv
    obtain ⟨hL, hP⟩ := (theoremA_eq_iff S hS).mp hv
    rw [hn] at hP
    have hne := hL.1
    set s := hi S fun c => c.1 + c.2
    set x := s - hi S Prod.fst
    set y := s - hi S Prod.snd
    set z := lo S fun c => c.1 + c.2
    obtain ⟨c1, hc1, e1⟩ := exists_hi hne Prod.fst
    obtain ⟨c2, hc2, e2⟩ := exists_hi hne Prod.snd
    obtain ⟨c3, hc3, e3⟩ := exists_lo hne Prod.fst
    obtain ⟨c4, hc4, e4⟩ := exists_lo hne Prod.snd
    have k1 := le_hi hc1 (fun c => c.1 + c.2); have k2 := le_hi hc2 (fun c => c.1 + c.2)
    have k3 := lo_le hc3 (fun c => c.1 + c.2); have k4 := lo_le hc4 (fun c => c.1 + c.2)
    have k5 := lo_le hc1 Prod.snd; have k6 := lo_le hc2 Prod.fst
    have k7 := le_hi hc3 Prod.snd; have k8 := le_hi hc4 Prod.fst
    have k9 := lo_le hc1 (fun c => c.1 + c.2); have k10 := le_hi hc3 (fun c => c.1 + c.2)
    obtain ⟨c5, hc5, e5⟩ := exists_hi hne fun c => c.1 + c.2
    obtain ⟨c6, hc6, e6⟩ := exists_lo hne fun c => c.1 + c.2
    have k11 := le_hi hc5 Prod.fst; have k12 := le_hi hc5 Prod.snd
    have k13 := lo_le hc6 Prod.fst; have k14 := lo_le hc6 Prod.snd
    try simp only at e1 e2 e3 e4 e5 e6 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 k12 k13 k14
    have hper : 3 * s - x - y - z = Item39.lam n := by
      rw [← hP]; simp only [latPerim, wid, s, x, y, z]; omega
    have hgood : Good n (Item39.lam n) (s, x, y, z) := by
      have hS' : hexOf (s, x, y, z) = S := by
        have := hL.2
        simp only [hexHull] at this
        rw [h1, h2] at this
        rw [← this]; simp only [hexOf, x, y]; congr 1 <;> ring
      show 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ x + y ≤ s ∧ y + z ≤ s ∧ x + z ≤ s ∧
        3 * s - x - y - z = Item39.lam n ∧
        (s + 1) * (s + 2) - x * (x + 1) - y * (y + 1) - z * (z + 1) = 2 * (n : ℤ)
      refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, hper, ?_⟩
      have hc := card_hexSet 0 (s - x) 0 (s - y) z s (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega)
      have : hexSet 0 (s - x) 0 (s - y) z s = S := hS'
      rw [this, hn] at hc
      rw [hc]; ring
    have hx : x ≤ s := by omega
    have hz : 0 ≤ z := by omega
    refine ⟨(s, x, y, z), ⟨⟨show 0 ≤ s by omega, show s ≤ Item39.lam n by omega⟩,
      show x ≤ Item39.lam n by omega, show y ≤ Item39.lam n by omega, hgood⟩, ?_⟩
    have := hL.2
    simp only [hexHull] at this
    rw [h1, h2] at this
    rw [← this]; simp only [hexOf, x, y]; congr 1 <;> ring
  · rintro ⟨p, ⟨-, -, -, hp⟩, rfl⟩
    obtain ⟨hne, l1, -, l2, -, -, -, hc, hP⟩ := good_tight hp
    have hLat : IsLatticeHex (hexOf p) := isLatticeHex_iff.mpr ⟨_, _, _, _, _, _, hne, rfl⟩
    refine ⟨isPolyhex_of_latticeHex hLat, hc, ?_, l1, l2⟩
    rw [latticeHex_hull hLat, hc, hP]
    push_cast; rfl

lemma hexOf_injOn (n : ℕ) : Set.InjOn hexOf (params n) := by
  intro p hp q hq hpq
  have tp := good_tight (mem_params.mp hp).2.2.2
  have tq := good_tight (mem_params.mp hq).2.2.2
  rw [hpq] at tp
  obtain ⟨s, x, y, z⟩ := p
  obtain ⟨s', x', y', z'⟩ := q
  simp only at tp tq
  have e1 : s = s' := by rw [← tp.2.2.2.2.2.2.1, tq.2.2.2.2.2.2.1]
  have e2 : z = z' := by rw [← tp.2.2.2.2.2.1, tq.2.2.2.2.2.1]
  have e3 : s - x = s' - x' := by rw [← tp.2.2.1, tq.2.2.1]
  have e4 : s - y = s' - y' := by rw [← tp.2.2.2.2.1, tq.2.2.2.2.1]
  simp only [Prod.mk.injEq]
  omega

lemma ncard_minimisers (n : ℕ) : (Minimisers n).ncard = (params n).card := by
  rw [minimisers_eq, Set.ncard_coe_finset, Finset.card_image_of_injOn (hexOf_injOn n)]

lemma params_check : ∀ n < 41, 1 ≤ n → (params n).card = Item39.transTab.getD (n - 1) 0 := by
  decide +kernel

/-- **Theorem C for `n ≤ 40`, up to translation.** For `1 ≤ n ≤ 40` the number of polyhexes
with `n` cells and the least hull area `n + λ(n)/6`, counted up to translation, is the entry of
Source's table, and it equals `F(D₀) = ω(D₀) r(D₀)`. -/
theorem minimisers_count (n : ℕ) (h1 : 1 ≤ n) (h40 : n ≤ 40) :
    (Minimisers n).ncard = Item39.transTab.getD (n - 1) 0 ∧
      ((Minimisers n).ncard : ℚ) = Item38.omega (Item39.D0 n) * Item38.r (Item39.D0 n) := by
  have hc : (Minimisers n).ncard = Item39.transTab.getD (n - 1) 0 := by
    rw [ncard_minimisers]; exact params_check n (by omega) h1
  refine ⟨hc, ?_⟩
  rw [hc, (Item39.source_table n h1 h40).2.1]

end DiscreteGeometry.Item39C
