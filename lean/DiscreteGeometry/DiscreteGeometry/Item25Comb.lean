import DiscreteGeometry.Polyhex.Defs
import DiscreteGeometry.Item31

/-!
# Item 25, combinatorial half: reflex vertices, perimeter and lattice width of a polyhex

Cells are in axial coordinates (`Polyhex.Cell = ℤ × ℤ`). The six neighbours of a cell `H`, in
counterclockwise order, are `H + nb j` for `j : Fin 6`. The vertex of `H` between `H + nb j` and
`H + nb (j + 1)` is shared by these three cells. For a finite set `S` and a cell `H ∉ S` we let
`rf S H` be the number of `j` with both `H + nb j` and `H + nb (j + 1)` in `S`. These are the reflex
vertices of the boundary of `S` at the cell `H`, and `reflexCount S` is their total number. The
geometric half (`Item25.lean`) shows that the hull of `S` gains at least `1/6` of a cell per reflex
vertex.

The main results of this file are, for a polyhex `S` with `n` cells:

* `reflex_ge_width`: `reflexCount S ≥ L`, where `L` is the sum of the widths of `S` in the three
  lattice directions (`c₁`, `c₂` and `c₁ + c₂`). This is the lattice perimeter of the hexagonal
  hull of the centres.
* `reflex_ge_perimeter`: `2 · reflexCount S ≥ p − 6`, where `p` is the number of boundary edges.
* `width_bound`: `12 n − 3 ≤ (L + 3)²`, by counting the lattice points of the hexagonal hull and
  Source's Lemma 10.1.

The first two come from three counts: the number `E` of adjacent pairs, the number `T` of triangles
of three mutually adjacent cells, and the identity `reflexCount S = 2E − 3T`. Rows give
`E ≤ 3n − L − 3`, and a connected spanning subgraph with `E − T` edges gives `n − 1 ≤ E − T`.
-/

namespace DiscreteGeometry.Item25

open Polyhex Finset

/-! ### Counting pairs and triangles -/

/-- The number of cells `c ∈ S` with `c + u ∈ S`. -/
def pcount (S : Finset Cell) (u : Cell) : ℕ := #(S.filter fun c => c + u ∈ S)

/-- The number of cells `c ∈ S` with `c + a ∈ S` and `c + b ∈ S`. -/
def tcount (S : Finset Cell) (a b : Cell) : ℕ := #(S.filter fun c => c + a ∈ S ∧ c + b ∈ S)

lemma pcount_neg (S : Finset Cell) (u : Cell) : pcount S (-u) = pcount S u := by
  unfold pcount
  refine Finset.card_bij (fun c _ => c + -u) ?_ ?_ ?_
  · intro c hc
    simp only [mem_filter] at hc ⊢
    exact ⟨hc.2, by simpa using hc.1⟩
  · intro a _ b _ h; simpa using h
  · intro c hc
    simp only [mem_filter] at hc
    exact ⟨c + u, by simp only [mem_filter]; exact ⟨hc.2, by simpa using hc.1⟩, by simp⟩

lemma tcount_swap (S : Finset Cell) (a b : Cell) : tcount S a b = tcount S b a := by
  unfold tcount; congr 1; ext c; simp [and_comm]

lemma tcount_shift (S : Finset Cell) (a b : Cell) : tcount S a b = tcount S (-a) (b - a) := by
  unfold tcount
  refine Finset.card_bij (fun c _ => c + a) ?_ ?_ ?_
  · intro c hc
    simp only [mem_filter] at hc ⊢
    exact ⟨hc.2.1, by simpa using hc.1, by simpa [add_sub_cancel] using hc.2.2⟩
  · intro x _ y _ h; simpa using h
  · intro c hc
    simp only [mem_filter] at hc
    refine ⟨c + -a, ?_, by simp⟩
    simp only [mem_filter]
    exact ⟨hc.2.1, by simpa using hc.1, by
      have := hc.2.2; rw [show c + -a + b = c + (b - a) by abel]; exact this⟩

/-! ### Intervals and widths -/

/-- Along a walk in a set of cells, a function that grows by at most one per step takes every
value between its values at the two ends. -/
lemma exists_val_of_walk (S : Finset Cell) (f : Cell → ℤ)
    (hf : ∀ c u, u ∈ units → f (c + u) ≤ f c + 1) :
    ∀ {x y : (S : Set Cell)} (_ : (hexGraph.induce (S : Set Cell)).Walk x y) (v : ℤ),
      f x ≤ v → v ≤ f y → ∃ c ∈ S, f c = v := by
  intro x y p
  induction p with
  | nil => intro v h1 h2; exact ⟨_, Subtype.mem _, le_antisymm h1 h2⟩
  | @cons a b _ h p ih =>
    intro v h1 h2
    by_cases hv : f a = v
    · exact ⟨a, Subtype.mem _, hv⟩
    · have hab : (b : Cell) - a ∈ units := h
      have : f b ≤ f a + 1 := by
        have := hf a (b - a) hab
        rwa [add_sub_cancel] at this
      exact ih v (by omega) h2

lemma exists_val (S : Finset Cell) (hS : IsPolyhex S) (f : Cell → ℤ)
    (hf : ∀ c u, u ∈ units → f (c + u) ≤ f c + 1) {c₀ c₁ : Cell} (h₀ : c₀ ∈ S) (h₁ : c₁ ∈ S)
    {v : ℤ} (hv₀ : f c₀ ≤ v) (hv₁ : v ≤ f c₁) : ∃ c ∈ S, f c = v := by
  obtain ⟨p⟩ := hS.2.preconnected ⟨c₀, h₀⟩ ⟨c₁, h₁⟩
  exact exists_val_of_walk S f hf p v hv₀ hv₁

/-- The largest value of `f` on `S` (zero for the empty set). -/
def hi (S : Finset Cell) (f : Cell → ℤ) : ℤ := if h : S.Nonempty then S.sup' h f else 0

/-- The smallest value of `f` on `S` (zero for the empty set). -/
def lo (S : Finset Cell) (f : Cell → ℤ) : ℤ := if h : S.Nonempty then S.inf' h f else 0

/-- The width of `S` with respect to `f`. -/
def wid (S : Finset Cell) (f : Cell → ℤ) : ℤ := hi S f - lo S f

lemma le_hi {S : Finset Cell} {c : Cell} (hc : c ∈ S) (f : Cell → ℤ) : f c ≤ hi S f := by
  have h : S.Nonempty := ⟨c, hc⟩
  simp only [hi, h, ↓reduceDIte]; exact le_sup' f hc

lemma lo_le {S : Finset Cell} {c : Cell} (hc : c ∈ S) (f : Cell → ℤ) : lo S f ≤ f c := by
  have h : S.Nonempty := ⟨c, hc⟩
  simp only [lo, h, ↓reduceDIte]; exact inf'_le f hc

lemma exists_hi {S : Finset Cell} (h : S.Nonempty) (f : Cell → ℤ) : ∃ c ∈ S, f c = hi S f := by
  simp only [hi, h, ↓reduceDIte]
  obtain ⟨c, hc, e⟩ := exists_mem_eq_sup' h f
  exact ⟨c, hc, e.symm⟩

lemma exists_lo {S : Finset Cell} (h : S.Nonempty) (f : Cell → ℤ) : ∃ c ∈ S, f c = lo S f := by
  simp only [lo, h, ↓reduceDIte]
  obtain ⟨c, hc, e⟩ := exists_mem_eq_inf' h f
  exact ⟨c, hc, e.symm⟩

/-- **Rows.** If `f` is constant along the unit step `u` and `g` grows by one along it, then the
cells `c ∈ S` with `c + u ∉ S` (the last cell of each row) number at least `wid S f + 1`. -/
lemma wid_add_one_le (S : Finset Cell) (hS : IsPolyhex S) (f g : Cell → ℤ) (u : Cell)
    (hf : ∀ c v, v ∈ units → f (c + v) ≤ f c + 1) (hfu : ∀ c, f (c + u) = f c)
    (hgu : ∀ c, g (c + u) = g c + 1) :
    wid S f + 1 ≤ #(S.filter fun c => c + u ∉ S) := by
  classical
  obtain ⟨c₀, h₀, e₀⟩ := exists_lo hS.1 f
  obtain ⟨c₁, h₁, e₁⟩ := exists_hi hS.1 f
  have sub : Icc (lo S f) (hi S f) ⊆ (S.filter fun c => c + u ∉ S).image f := by
    intro v hv
    rw [mem_Icc] at hv
    obtain ⟨c, hc, hcv⟩ := exists_val S hS f hf h₀ h₁ (v := v) (by omega) (by omega)
    have hfib : (S.filter fun d => f d = v).Nonempty := ⟨c, by simp [hc, hcv]⟩
    obtain ⟨d, hd, hmax⟩ := exists_max_image _ g hfib
    simp only [mem_filter] at hd
    refine mem_image.mpr ⟨d, ?_, hd.2⟩
    simp only [mem_filter]
    refine ⟨hd.1, fun hdu => ?_⟩
    have := hmax (d + u) (by simp [hdu, hfu, hd.2])
    rw [hgu] at this; omega
  have h1 := card_le_card sub
  have h2 := card_image_le (s := S.filter fun c => c + u ∉ S) (f := f)
  rw [Int.card_Icc] at h1
  unfold wid
  have : lo S f ≤ hi S f := (lo_le h₁ f).trans (le_hi h₁ f)
  omega

lemma pcount_add_wid_le (S : Finset Cell) (hS : IsPolyhex S) (f g : Cell → ℤ) (u : Cell)
    (hf : ∀ c v, v ∈ units → f (c + v) ≤ f c + 1) (hfu : ∀ c, f (c + u) = f c)
    (hgu : ∀ c, g (c + u) = g c + 1) :
    (pcount S u : ℤ) + wid S f + 1 ≤ S.card := by
  have h := wid_add_one_le S hS f g u hf hfu hgu
  have e := card_filter_add_card_filter_not (s := S) (fun c => c + u ∈ S)
  unfold pcount
  omega

/-! ### A connected spanning subgraph with `E − T` edges -/

/-- The kept edges: every edge `c, c + (1,0)`, and an edge `c, c + (0,1)` or `c, c + (1,-1)` only
when the third cell of the triangle on its left is missing. -/
def keep (S : Finset Cell) (c d : Cell) : Prop :=
  d = c + (1, 0) ∨ (d = c + (0, 1) ∧ c + (-1, 1) ∉ S) ∨ (d = c + (1, -1) ∧ c + (0, -1) ∉ S)

/-- The subgraph of kept edges on the cells of `S`. -/
def sub (S : Finset Cell) : SimpleGraph {c // c ∈ S} :=
  SimpleGraph.fromRel fun x y => keep S x.1 y.1

lemma sub_adj {S : Finset Cell} {c d : Cell} (hc : c ∈ S) (hd : d ∈ S) (h : keep S c d) :
    (sub S).Adj ⟨c, hc⟩ ⟨d, hd⟩ := by
  rw [sub, SimpleGraph.fromRel_adj]
  refine ⟨fun e => ?_, Or.inl h⟩
  have e' : c = d := congrArg Subtype.val e
  subst e'
  rcases h with h | h | h
  · simp [Prod.ext_iff] at h
  · simp [Prod.ext_iff] at h
  · simp [Prod.ext_iff] at h

lemma reach_aux (S : Finset Cell) (m : ℤ) (hm : ∀ c ∈ S, m ≤ c.1) (k : ℕ) :
    (∀ c (hc : c ∈ S) (hc' : c + (0, 1) ∈ S), 2 * (c.1 - m) = k →
        (sub S).Reachable ⟨c, hc⟩ ⟨c + (0, 1), hc'⟩) ∧
      (∀ d (hd : d ∈ S) (hd' : d + (1, -1) ∈ S), 2 * (d.1 - m) + 1 = k →
        (sub S).Reachable ⟨d, hd⟩ ⟨d + (1, -1), hd'⟩) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  constructor
  · intro c hc hc' hk
    by_cases h : c + (-1, 1) ∈ S
    · set d := c + (-1, 1) with hd
      have hdd : d + (1, -1) = c := by rw [hd]; ext <;> simp
      have hdm := hm d h
      have hdc : d.1 = c.1 - 1 := by rw [hd]; simp; ring
      have k1 : 2 * (d.1 - m) + 1 = ((k - 1 : ℕ) : ℤ) := by omega
      have r1 := (ih (k - 1) (by omega)).2 d h (by rw [hdd]; exact hc) k1
      have e : (⟨d + (1, -1), by rw [hdd]; exact hc⟩ : {c // c ∈ S}) = ⟨c, hc⟩ :=
        Subtype.ext hdd
      rw [e] at r1
      refine r1.symm.trans (SimpleGraph.Adj.reachable (sub_adj h hc' (Or.inl ?_)))
      rw [hd]; ext <;> simp
    · exact SimpleGraph.Adj.reachable (sub_adj hc hc' (Or.inr (Or.inl ⟨rfl, h⟩)))
  · intro d hd hd' hk
    by_cases h : d + (0, -1) ∈ S
    · set e := d + (0, -1) with he
      have hee : e + (0, 1) = d := by rw [he]; ext <;> simp
      have hec : e.1 = d.1 := by rw [he]; simp
      have k1 : 2 * (e.1 - m) = ((k - 1 : ℕ) : ℤ) := by omega
      have r1 := (ih (k - 1) (by omega)).1 e h (by rw [hee]; exact hd) k1
      have e' : (⟨e + (0, 1), by rw [hee]; exact hd⟩ : {c // c ∈ S}) = ⟨d, hd⟩ :=
        Subtype.ext hee
      rw [e'] at r1
      refine r1.symm.trans (SimpleGraph.Adj.reachable (sub_adj h hd' (Or.inl ?_)))
      rw [he]; ext <;> simp
    · exact SimpleGraph.Adj.reachable (sub_adj hd hd' (Or.inr (Or.inr ⟨rfl, h⟩)))

lemma sub_connected (S : Finset Cell) (hS : IsPolyhex S) : (sub S).Connected := by
  classical
  set m := lo S Prod.fst
  have hm : ∀ c ∈ S, m ≤ c.1 := fun c hc => lo_le hc Prod.fst
  have claim1 : ∀ c (hc : c ∈ S) (hc' : c + (0, 1) ∈ S),
      (sub S).Reachable ⟨c, hc⟩ ⟨c + (0, 1), hc'⟩ := fun c hc hc' =>
    (reach_aux S m hm (2 * (c.1 - m)).toNat).1 c hc hc' (by have := hm c hc; omega)
  have claim2 : ∀ d (hd : d ∈ S) (hd' : d + (1, -1) ∈ S),
      (sub S).Reachable ⟨d, hd⟩ ⟨d + (1, -1), hd'⟩ := fun d hd hd' =>
    (reach_aux S m hm (2 * (d.1 - m) + 1).toNat).2 d hd hd' (by have := hm d hd; omega)
  have adj : ∀ x y : (S : Set Cell), (hexGraph.induce (S : Set Cell)).Adj x y →
      (sub S).Reachable ⟨x.1, x.2⟩ ⟨y.1, y.2⟩ := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ h
    have hu : y - x ∈ units := h
    have hx' : x ∈ S := hx
    have hy' : y ∈ S := hy
    have hyx : y = x + (y - x) := by abel
    simp only [units, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with hu | hu | hu | hu | hu | hu <;> rw [hu] at hyx
    · exact (sub_adj hx' hy' (Or.inl hyx)).reachable
    · have hxy : x = y + (1, 0) := by rw [hyx]; ext <;> simp
      exact (sub_adj hy' hx' (Or.inl hxy)).reachable.symm
    · subst hyx; exact claim1 x hx' hy'
    · have hxy : x = y + (0, 1) := by rw [hyx]; ext <;> simp
      subst hxy; exact (claim1 y hy' hx').symm
    · subst hyx; exact claim2 x hx' hy'
    · have hxy : x = y + (1, -1) := by rw [hyx]; ext <;> simp
      subst hxy; exact (claim2 y hy' hx').symm
  have reach : ∀ x y : (S : Set Cell), (hexGraph.induce (S : Set Cell)).Reachable x y →
      (sub S).Reachable ⟨x.1, x.2⟩ ⟨y.1, y.2⟩ := by
    intro x y ⟨p⟩
    induction p with
    | nil => rfl
    | cons h _ ih => exact (adj _ _ h).trans ih
  obtain ⟨c, hc⟩ := hS.1
  have : Nonempty {c // c ∈ S} := ⟨⟨c, hc⟩⟩
  refine ⟨fun x y => ?_⟩
  exact reach ⟨x.1, x.2⟩ ⟨y.1, y.2⟩ (hS.2.preconnected _ _)

/-- **Spanning subgraph count.** `n ≤ #A₀ + #A₁ + #A₂ + 1`, where the `Aᵢ` list the kept edges. -/
lemma card_le_kept (S : Finset Cell) (hS : IsPolyhex S) :
    S.card ≤ #(S.filter fun c => c + (1, 0) ∈ S) +
      #(S.filter fun c => c + (0, 1) ∈ S ∧ c + (-1, 1) ∉ S) +
      #(S.filter fun c => c + (1, -1) ∈ S ∧ c + (0, -1) ∉ S) + 1 := by
  classical
  have h := (sub_connected S hS).card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, Nat.card_eq_fintype_card,
    ← SimpleGraph.edgeFinset_card] at h
  set B := (S.filter fun c => c + (1, 0) ∈ S).image (fun c => s(c, c + (1, 0))) ∪
    (S.filter fun c => c + (0, 1) ∈ S ∧ c + (-1, 1) ∉ S).image (fun c => s(c, c + (0, 1))) ∪
    (S.filter fun c => c + (1, -1) ∈ S ∧ c + (0, -1) ∉ S).image (fun c => s(c, c + (1, -1)))
  have hsub : (sub S).edgeFinset.map
      ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩ ⊆ B := by
    intro e he
    rw [Finset.mem_map] at he
    obtain ⟨e', he', rfl⟩ := he
    induction e' using Sym2.ind with
    | _ x y =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, sub, SimpleGraph.fromRel_adj] at he'
    obtain ⟨-, hk⟩ := he'
    simp only [Function.Embedding.coeFn_mk, Sym2.map_mk]
    have key : ∀ a b : {c // c ∈ S}, keep S a.1 b.1 → s(a.1, b.1) ∈ B := by
      rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
      simp only [B, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
      rcases hab with h | ⟨h, h'⟩ | ⟨h, h'⟩ <;> subst h
      · exact Or.inl (Or.inl ⟨a, ⟨ha, hb⟩, rfl⟩)
      · exact Or.inl (Or.inr ⟨a, ⟨ha, hb, h'⟩, rfl⟩)
      · exact Or.inr ⟨a, ⟨ha, hb, h'⟩, rfl⟩
    rcases hk with hk | hk
    · exact key x y hk
    · rw [Sym2.eq_swap]; exact key y x hk
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_map] at h1
  have h2 : B.card ≤ _ := (Finset.card_union_le _ _).trans
    (add_le_add (Finset.card_union_le _ _) le_rfl)
  have h3 := (add_le_add (add_le_add (Finset.card_image_le (s := S.filter fun c => c + (1, 0) ∈ S)
    (f := fun c => s(c, c + (1, 0))))
    (Finset.card_image_le (s := S.filter fun c => c + (0, 1) ∈ S ∧ c + (-1, 1) ∉ S)
    (f := fun c => s(c, c + (0, 1)))))
    (Finset.card_image_le (s := S.filter fun c => c + (1, -1) ∈ S ∧ c + (0, -1) ∉ S)
    (f := fun c => s(c, c + (1, -1)))))
  omega

/-! ### Reflex vertices -/

/-- The six neighbour steps in counterclockwise order. -/
def nb : Fin 6 → Cell := ![(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]

/-- The number of reflex vertices of `S` on the cell `H`: the `j` with `H + nb j ∈ S` and
`H + nb (j + 1) ∈ S`. -/
def rf (S : Finset Cell) (H : Cell) : ℕ := #(univ.filter fun j : Fin 6 => H + nb j ∈ S ∧ H + nb (j + 1) ∈ S)

/-- The cells of `S` and their neighbours. -/
def nbhd (S : Finset Cell) : Finset Cell := S ∪ univ.biUnion fun j : Fin 6 => S.image (· - nb j)

lemma subset_nbhd (S : Finset Cell) : S ⊆ nbhd S := subset_union_left

lemma mem_nbhd {S : Finset Cell} {H : Cell} (j : Fin 6) (h : H + nb j ∈ S) : H ∈ nbhd S := by
  simp only [nbhd, mem_union, mem_biUnion, mem_univ, true_and, mem_image]
  exact Or.inr ⟨j, H + nb j, h, by simp⟩

/-- The number of reflex vertices of `S`: the vertices shared by two cells of `S` and one cell
outside `S`, counted at the outside cell. -/
def reflexCount (S : Finset Cell) : ℕ := ∑ H ∈ nbhd S \ S, rf S H

lemma sum_rf (S : Finset Cell) (X : Finset Cell) :
    ∑ H ∈ X, rf S H = ∑ j : Fin 6, #(X.filter fun H => H + nb j ∈ S ∧ H + nb (j + 1) ∈ S) := by
  simp only [rf, card_filter]
  exact Finset.sum_comm

lemma count_nbhd (S : Finset Cell) (j : Fin 6) :
    #((nbhd S).filter fun H => H + nb j ∈ S ∧ H + nb (j + 1) ∈ S) = pcount S (nb (j + 1) - nb j) := by
  unfold pcount
  refine Finset.card_bij (fun H _ => H + nb j) ?_ ?_ ?_
  · intro H hH
    simp only [mem_filter] at hH ⊢
    exact ⟨hH.2.1, by rw [show H + nb j + (nb (j + 1) - nb j) = H + nb (j + 1) by abel]; exact hH.2.2⟩
  · intro a _ b _ h; simpa using h
  · intro c hc
    simp only [mem_filter] at hc
    refine ⟨c - nb j, ?_, by simp⟩
    simp only [mem_filter]
    refine ⟨mem_nbhd j (by simpa using hc.1), by simpa using hc.1, ?_⟩
    rw [show c - nb j + nb (j + 1) = c + (nb (j + 1) - nb j) by abel]; exact hc.2

/-- **The reflex identity.** `reflexCount S = 2E − 3T`, with `E = E₀ + E₁ + E₂` the number of
adjacent pairs (split by direction) and `T = T↑ + T↓` the number of triangles of three cells. -/
lemma reflexCount_eq (S : Finset Cell) :
    (reflexCount S : ℤ) = 2 * (pcount S (1, 0) + pcount S (0, 1) + pcount S (1, -1))
      - 3 * (tcount S (1, 0) (0, 1) + tcount S (1, -1) (1, 0)) := by
  have hX := sum_rf S (nbhd S)
  have hS := sum_rf S S
  have hsd := Finset.sum_sdiff (f := rf S) (subset_nbhd S)
  simp only [count_nbhd] at hX
  simp only [Fin.sum_univ_six] at hX hS
  have t0 : #(S.filter fun H => H + nb 0 ∈ S ∧ H + nb (0 + 1) ∈ S) = tcount S (1, 0) (0, 1) := rfl
  have t1 : #(S.filter fun H => H + nb 1 ∈ S ∧ H + nb (1 + 1) ∈ S) = tcount S (1, -1) (1, 0) := by
    rw [show #(S.filter fun H => H + nb 1 ∈ S ∧ H + nb (1 + 1) ∈ S) = tcount S (0, 1) (-1, 1) from rfl,
      tcount_swap, tcount_shift]
    congr 1
  have t2 : #(S.filter fun H => H + nb 2 ∈ S ∧ H + nb (2 + 1) ∈ S) = tcount S (1, 0) (0, 1) := by
    rw [show #(S.filter fun H => H + nb 2 ∈ S ∧ H + nb (2 + 1) ∈ S) = tcount S (-1, 1) (-1, 0) from rfl,
      tcount_swap, tcount_shift]
    congr 1
  have t3 : #(S.filter fun H => H + nb 3 ∈ S ∧ H + nb (3 + 1) ∈ S) = tcount S (1, -1) (1, 0) := by
    rw [show #(S.filter fun H => H + nb 3 ∈ S ∧ H + nb (3 + 1) ∈ S) = tcount S (-1, 0) (0, -1) from rfl,
      tcount_shift, tcount_swap]
    congr 1
  have t4 : #(S.filter fun H => H + nb 4 ∈ S ∧ H + nb (4 + 1) ∈ S) = tcount S (1, 0) (0, 1) := by
    rw [show #(S.filter fun H => H + nb 4 ∈ S ∧ H + nb (4 + 1) ∈ S) = tcount S (0, -1) (1, -1) from rfl,
      tcount_shift, tcount_swap]
    congr 1
  have t5 : #(S.filter fun H => H + nb 5 ∈ S ∧ H + nb (5 + 1) ∈ S) = tcount S (1, -1) (1, 0) := rfl
  have p0 : pcount S (nb (0 + 1) - nb 0) = pcount S (1, -1) := by
    rw [← pcount_neg]; congr 1
  have p1 : pcount S (nb (1 + 1) - nb 1) = pcount S (1, 0) := by
    rw [← pcount_neg]; congr 1
  have p2 : pcount S (nb (2 + 1) - nb 2) = pcount S (0, 1) := by
    rw [← pcount_neg]; congr 1
  have p3 : pcount S (nb (3 + 1) - nb 3) = pcount S (1, -1) := by congr 1
  have p4 : pcount S (nb (4 + 1) - nb 4) = pcount S (1, 0) := by congr 1
  have p5 : pcount S (nb (5 + 1) - nb 5) = pcount S (0, 1) := by congr 1
  rw [t0, t1, t2, t3, t4, t5] at hS
  rw [p0, p1, p2, p3, p4, p5] at hX
  unfold reflexCount
  omega

/-! ### The three inequalities -/

/-- The lattice perimeter of the hexagonal hull of the centres: the sum of the widths in the
three lattice directions. -/
def latPerim (S : Finset Cell) : ℤ := wid S Prod.fst + wid S Prod.snd + wid S fun c => c.1 + c.2

/-- The number of boundary edges: pairs of a cell of `S` and a neighbour outside `S`. -/
def perim (S : Finset Cell) : ℕ := ∑ j : Fin 6, #(S.filter fun c => c + nb j ∉ S)

lemma units_le {u : Cell} (hu : u ∈ units) : u.1 ≤ 1 ∧ u.2 ≤ 1 ∧ u.1 + u.2 ≤ 1 := by
  simp only [units, Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with h | h | h | h | h | h <;> subst h <;> decide

/-- Rows in the three directions: `E + L + 3 ≤ 3n`. -/
lemma pairs_le (S : Finset Cell) (hS : IsPolyhex S) :
    (pcount S (1, 0) + pcount S (0, 1) + pcount S (1, -1) : ℤ) + latPerim S + 3 ≤ 3 * S.card := by
  have h0 := pcount_add_wid_le S hS Prod.snd Prod.fst (1, 0)
    (fun c u hu => by have := (units_le hu).2.1; simp; omega) (fun c => by simp)
    (fun c => by simp)
  have h1 := pcount_add_wid_le S hS Prod.fst Prod.snd (0, 1)
    (fun c u hu => by have := (units_le hu).1; simp; omega) (fun c => by simp)
    (fun c => by simp)
  have h2 := pcount_add_wid_le S hS (fun c => c.1 + c.2) Prod.fst (1, -1)
    (fun c u hu => by have := (units_le hu).2.2; simp; omega) (fun c => by simp; ring)
    (fun c => by simp)
  unfold latPerim
  omega

lemma card_filter_split (S : Finset Cell) (P Q : Cell → Prop) [DecidablePred P] [DecidablePred Q] :
    #(S.filter fun c => P c ∧ ¬ Q c) + #(S.filter fun c => P c ∧ Q c) = #(S.filter P) := by
  have := card_filter_add_card_filter_not (s := S.filter P) Q
  rw [filter_filter, filter_filter] at this
  omega

/-- Triangles: `n + T ≤ E + 1`. -/
lemma triangles_le (S : Finset Cell) (hS : IsPolyhex S) :
    (S.card : ℤ) + (tcount S (1, 0) (0, 1) + tcount S (1, -1) (1, 0))
      ≤ pcount S (1, 0) + pcount S (0, 1) + pcount S (1, -1) + 1 := by
  classical
  have h := card_le_kept S hS
  have e1 := card_filter_split S (fun c => c + (0, 1) ∈ S) (fun c => c + (-1, 1) ∈ S)
  have e2 := card_filter_split S (fun c => c + (1, -1) ∈ S) (fun c => c + (0, -1) ∈ S)
  have t1 : #(S.filter fun c => c + (0, 1) ∈ S ∧ c + (-1, 1) ∈ S) = tcount S (1, -1) (1, 0) := by
    rw [show #(S.filter fun c => c + (0, 1) ∈ S ∧ c + (-1, 1) ∈ S) = tcount S (0, 1) (-1, 1) from rfl,
      tcount_swap, tcount_shift]
    congr 1
  have t2 : #(S.filter fun c => c + (1, -1) ∈ S ∧ c + (0, -1) ∈ S) = tcount S (1, 0) (0, 1) := by
    rw [show #(S.filter fun c => c + (1, -1) ∈ S ∧ c + (0, -1) ∈ S) = tcount S (1, -1) (0, -1) from rfl,
      tcount_swap, tcount_shift, tcount_swap]
    congr 1
  have p1 : #(S.filter fun c => c + (0, 1) ∈ S) = pcount S (0, 1) := rfl
  have p2 : #(S.filter fun c => c + (1, -1) ∈ S) = pcount S (1, -1) := rfl
  have p0 : #(S.filter fun c => c + (1, 0) ∈ S) = pcount S (1, 0) := rfl
  omega

/-- **Reflex vertices against the lattice perimeter.** A polyhex has at least `L` reflex vertices,
where `L` is the lattice perimeter of the hexagonal hull of its centres. -/
theorem reflex_ge_width (S : Finset Cell) (hS : IsPolyhex S) : latPerim S ≤ reflexCount S := by
  have h1 := pairs_le S hS
  have h2 := triangles_le S hS
  have h3 := reflexCount_eq S
  omega

lemma perim_eq (S : Finset Cell) :
    (perim S : ℤ) = 6 * S.card - 2 * (pcount S (1, 0) + pcount S (0, 1) + pcount S (1, -1)) := by
  have e : ∀ j : Fin 6, (#(S.filter fun c => c + nb j ∉ S) : ℤ) = S.card - pcount S (nb j) := by
    intro j
    have := card_filter_add_card_filter_not (s := S) (fun c => c + nb j ∈ S)
    unfold pcount; omega
  unfold perim
  push_cast
  simp only [e, Fin.sum_univ_six]
  have q2 : pcount S (nb 2) = pcount S (1, -1) := by rw [← pcount_neg]; congr 1
  have q3 : pcount S (nb 3) = pcount S (1, 0) := by rw [← pcount_neg]; congr 1
  have q4 : pcount S (nb 4) = pcount S (0, 1) := by rw [← pcount_neg]; congr 1
  have q0 : pcount S (nb 0) = pcount S (1, 0) := rfl
  have q1 : pcount S (nb 1) = pcount S (0, 1) := rfl
  have q5 : pcount S (nb 5) = pcount S (1, -1) := rfl
  rw [q0, q1, q2, q3, q4, q5]
  ring

/-- **Reflex vertices against the perimeter.** A polyhex with `p` boundary edges has at least
`(p − 6)/2` reflex vertices. -/
theorem reflex_ge_perimeter (S : Finset Cell) (hS : IsPolyhex S) :
    (perim S : ℤ) - 6 ≤ 2 * reflexCount S := by
  have h2 := triangles_le S hS
  have h3 := reflexCount_eq S
  have h4 := perim_eq S
  omega

/-! ### Counting the hexagonal hull -/

/-- The lattice triangle `c₁ ≥ a`, `c₂ ≥ b`, `c₁ + c₂ ≤ a + b + k`. -/
def tri (a b k : ℤ) : Finset Cell :=
  ((Icc a (a + k)) ×ˢ (Icc b (b + k))).filter fun c => c.1 + c.2 ≤ a + b + k

lemma mem_tri {a b k : ℤ} {c : Cell} : c ∈ tri a b k ↔ a ≤ c.1 ∧ b ≤ c.2 ∧ c.1 + c.2 ≤ a + b + k := by
  simp only [tri, mem_filter, mem_product, mem_Icc]
  constructor
  · rintro ⟨⟨⟨h1, -⟩, h2, -⟩, h3⟩; exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨⟨h1, by omega⟩, h2, by omega⟩, h3⟩

lemma card_tri (a b : ℤ) (t : ℕ) : 2 * #(tri a b ((t : ℤ) - 1)) = t * (t + 1) := by
  induction t with
  | zero =>
    have : tri a b (-1) = ∅ := by
      ext c; simp only [mem_tri, Finset.notMem_empty, iff_false]; omega
    simp [this]
  | succ t ih =>
    have e : tri a b (((t + 1 : ℕ) : ℤ) - 1) = tri a b ((t : ℤ) - 1) ∪
        (Icc a (a + t)).image (fun i => (i, a + b + t - i)) := by
      ext c
      simp only [mem_tri, mem_union, mem_image, mem_Icc]
      push_cast
      constructor
      · rintro ⟨h1, h2, h3⟩
        by_cases h : c.1 + c.2 ≤ a + b + (t - 1)
        · exact Or.inl ⟨h1, h2, h⟩
        · exact Or.inr ⟨c.1, ⟨h1, by omega⟩, by ext <;> simp; omega⟩
      · rintro (⟨h1, h2, h3⟩ | ⟨i, ⟨h1, h2⟩, rfl⟩)
        · exact ⟨h1, h2, by omega⟩
        · simp only; omega
    have hd : Disjoint (tri a b ((t : ℤ) - 1)) ((Icc a (a + t)).image (fun i => (i, a + b + t - i))) := by
      rw [Finset.disjoint_left]
      intro c hc hc'
      rw [mem_tri] at hc
      obtain ⟨i, -, rfl⟩ := mem_image.mp hc'
      simp only at hc; omega
    have hi : ((Icc a (a + t)).image (fun i => (i, a + b + t - i))).card = t + 1 := by
      rw [card_image_of_injective _ (fun i j h => by simpa using congrArg Prod.fst h), Int.card_Icc]
      omega
    rw [e, card_union_of_disjoint hd, hi, mul_add, ih]
    ring

lemma hex_count (S : Finset Cell) (m1 M1 m2 M2 m3 M3 : ℤ)
    (bnd : ∀ c ∈ S, m1 ≤ c.1 ∧ c.1 ≤ M1 ∧ m2 ≤ c.2 ∧ c.2 ≤ M2 ∧ m3 ≤ c.1 + c.2 ∧ c.1 + c.2 ≤ M3)
    (g1 : m3 ≥ m1 + m2) (g2 : M3 ≥ M1 + m2) (g3 : M3 ≥ m1 + M2) (g4 : M3 ≤ M1 + M2)
    (g5 : m3 ≤ M1 + m2) (g6 : m3 ≤ m1 + M2) (g7 : m1 ≤ M1) (g8 : m2 ≤ M2) :
    12 * (S.card : ℤ) - 3 ≤ ((M1 - m1) + (M2 - m2) + (M3 - m3) + 3) ^ 2 := by
  classical
  obtain ⟨s, rfl⟩ : ∃ s, M3 = s + m1 + m2 := ⟨M3 - m1 - m2, by ring⟩
  obtain ⟨x, rfl⟩ : ∃ x, M1 = s + m1 - x := ⟨s + m1 - M1, by ring⟩
  obtain ⟨y, rfl⟩ : ∃ y, M2 = s + m2 - y := ⟨s + m2 - M2, by ring⟩
  obtain ⟨z, rfl⟩ : ∃ z, m3 = z + m1 + m2 := ⟨m3 - m1 - m2, by ring⟩
  have hx : 0 ≤ x := by omega
  have hy : 0 ≤ y := by omega
  have hz : 0 ≤ z := by omega
  have hs : 0 ≤ s := by omega
  have hsub : S ∪ tri (s + m1 - x + 1) m2 (x - 1) ∪ tri m1 (s + m2 - y + 1) (y - 1) ∪
      tri m1 m2 (z - 1) ⊆ tri m1 m2 s := by
    intro c hc
    simp only [mem_union, mem_tri] at hc ⊢
    rcases hc with ((hc | hc) | hc) | hc
    · have := bnd c hc; omega
    · omega
    · omega
    · omega
  have d1 : Disjoint S (tri (s + m1 - x + 1) m2 (x - 1)) := by
    rw [Finset.disjoint_left]; intro c hc hc'; rw [mem_tri] at hc'; have := bnd c hc; omega
  have d2 : Disjoint (S ∪ tri (s + m1 - x + 1) m2 (x - 1)) (tri m1 (s + m2 - y + 1) (y - 1)) := by
    rw [Finset.disjoint_left]; intro c hc hc'; rw [mem_tri] at hc'
    rcases mem_union.mp hc with hc | hc
    · have := bnd c hc; omega
    · rw [mem_tri] at hc; omega
  have d3 : Disjoint (S ∪ tri (s + m1 - x + 1) m2 (x - 1) ∪ tri m1 (s + m2 - y + 1) (y - 1))
      (tri m1 m2 (z - 1)) := by
    rw [Finset.disjoint_left]; intro c hc hc'; rw [mem_tri] at hc'
    rcases mem_union.mp hc with hc | hc
    · rcases mem_union.mp hc with hc | hc
      · have := bnd c hc; omega
      · rw [mem_tri] at hc; omega
    · rw [mem_tri] at hc; omega
  have hc := card_le_card hsub
  rw [card_union_of_disjoint d3, card_union_of_disjoint d2, card_union_of_disjoint d1] at hc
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
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, es, ex, ey, ez] at cT' c1' c2' c3'
  have hc'' : ((S.card + #(tri (s + m1 - x + 1) m2 (x - 1)) + #(tri m1 (s + m2 - y + 1) (y - 1)) +
      #(tri m1 m2 (z - 1)) : ℕ) : ℤ) ≤ (#(tri m1 m2 s) : ℤ) := by exact_mod_cast hc
  push_cast at hc''
  have key : (3 * s - x - y - z + 3) ^ 2 - (6 * ((s + 1) * (s + 1 + 1)) - 6 * (x * (x + 1)) -
      6 * (y * (y + 1)) - 6 * (z * (z + 1))) + 3 =
      3 * (s - x - y - z) ^ 2 + 2 * ((x - y) ^ 2 + (y - z) ^ 2 + (x - z) ^ 2) := by ring
  have e2 : (s + m1 - x - m1) + (s + m2 - y - m2) + (s + m1 + m2 - (z + m1 + m2)) + 3 =
      3 * s - x - y - z + 3 := by ring
  rw [e2]
  nlinarith [sq_nonneg (s - x - y - z), sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (x - z)]

/-- **The isoperimetric count.** A nonempty finite set of cells with lattice perimeter `L` has at
most `((L + 3)² + 3)/12` cells: `12n − 3 ≤ (L + 3)²`. -/
theorem width_bound (S : Finset Cell) (hS : S.Nonempty) :
    12 * (S.card : ℤ) - 3 ≤ (latPerim S + 3) ^ 2 := by
  have bnd : ∀ c ∈ S, lo S Prod.fst ≤ c.1 ∧ c.1 ≤ hi S Prod.fst ∧ lo S Prod.snd ≤ c.2 ∧
      c.2 ≤ hi S Prod.snd ∧ lo S (fun c => c.1 + c.2) ≤ c.1 + c.2 ∧
      c.1 + c.2 ≤ hi S (fun c => c.1 + c.2) :=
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
  have := hex_count S _ _ _ _ _ _ bnd (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  simpa only [latPerim, wid] using this

end DiscreteGeometry.Item25
