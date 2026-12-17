import Mathlib

/-!
# Item 24: Lemma V of Source II.8 (the tree lemma)

**Lemma V.** Every tree with at least 3 vertices and maximum degree at most 3 has a leaf whose
neighbour has degree 2, or a vertex of degree 3 with at least two leaf neighbours.

Source proves this with a longest path. The Lean proof below counts degrees instead. With `nᵢ`
vertices of degree `i`, the handshake lemma for a tree gives `n₁ = n₃ + 2`. If the lemma failed,
every leaf would hang on a vertex of degree 3 (a neighbour of degree 1 is impossible when there
are at least 3 vertices) and no vertex of degree 3 would carry two leaves, so leaves would inject
into vertices of degree 3 and `n₁ ≤ n₃`, a contradiction.
-/

namespace DiscreteGeometry

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A set closed under adjacency contains every vertex reachable from it. -/
lemma walk_mem_of_closed (G : SimpleGraph V) (T : Set V) (hT : ∀ u v, u ∈ T → G.Adj u v → v ∈ T)
    {u v : V} (w : G.Walk u v) (hu : u ∈ T) : v ∈ T := by
  induction w with
  | nil => exact hu
  | cons h _ ih => exact ih (hT _ _ hu h)

theorem lemmaV (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree)
    (h3 : 3 ≤ Fintype.card V) (hdeg : ∀ v, G.degree v ≤ 3) :
    (∃ p x, G.degree p = 1 ∧ G.Adj p x ∧ G.degree x = 2) ∨
    (∃ x p q, p ≠ q ∧ G.Adj x p ∧ G.Adj x q ∧ G.degree p = 1 ∧ G.degree q = 1 ∧
      G.degree x = 3) := by
  classical
  by_contra hneg
  push Not at hneg
  obtain ⟨hA, hB⟩ := hneg
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hpos : ∀ v, 1 ≤ G.degree v := fun v => hT.connected.preconnected.degree_pos_of_nontrivial v
  -- the unique neighbour of a leaf
  have leafNbr : ∀ p, G.degree p = 1 → ∃ x, G.Adj p x ∧ ∀ y, G.Adj p y → y = x := by
    intro p hp
    obtain ⟨x, hx, hu⟩ := (degree_eq_one_iff_existsUnique_adj).mp hp
    exact ⟨x, hx, hu⟩
  -- the neighbour of a leaf has degree 3
  have nbr3 : ∀ p x, G.degree p = 1 → G.Adj p x → G.degree x = 3 := by
    intro p x hp hpx
    have hx1 : G.degree x ≠ 1 := by
      intro hx1
      obtain ⟨y, -, hy⟩ := leafNbr x hx1
      obtain ⟨z, -, hz⟩ := leafNbr p hp
      -- `{p, x}` is closed under adjacency, so it is everything
      have closed : ∀ u v, u ∈ ({p, x} : Set V) → G.Adj u v → v ∈ ({p, x} : Set V) := by
        intro u v hu huv
        rcases hu with h | h
        · rw [h] at huv
          exact Or.inr (by rw [Set.mem_singleton_iff, hz v huv, hz x hpx])
        · rw [Set.mem_singleton_iff] at h
          rw [h] at huv
          exact Or.inl (by rw [hy v huv, hy p hpx.symm])
      have hall : ∀ w, w = p ∨ w = x := fun w => by
        obtain ⟨wk⟩ := hT.connected.preconnected p w
        exact walk_mem_of_closed G _ closed wk (Or.inl rfl)
      have : Fintype.card V ≤ 2 := by
        rw [← Finset.card_univ]
        calc (univ : Finset V).card ≤ ({p, x} : Finset V).card := by
              apply card_le_card; intro w _; simpa using hall w
          _ ≤ 2 := card_le_two
      omega
    have hx2 : G.degree x ≠ 2 := fun h => hA p x hp hpx h
    have := hdeg x
    have := hpos x
    omega
  -- handshake: n₁ = n₃ + 2
  set L := univ.filter (fun v => G.degree v = 1)
  set D := univ.filter (fun v => G.degree v = 3)
  have hsum := G.sum_degrees_eq_twice_card_edges
  have hedge := hT.card_edgeFinset
  have hcount : L.card = D.card + 2 := by
    have key : ∑ v, (G.degree v + if G.degree v = 1 then 1 else 0)
        = ∑ v, (2 + if G.degree v = 3 then 1 else 0) := by
      refine sum_congr rfl fun v _ => ?_
      have := hdeg v; have := hpos v
      rcases (by omega : G.degree v = 1 ∨ G.degree v = 2 ∨ G.degree v = 3) with h | h | h <;>
        simp [h]
    rw [sum_add_distrib, sum_add_distrib, sum_boole, sum_boole, sum_const, card_univ,
      smul_eq_mul] at key
    have hL : L.card = (univ.filter (fun v => G.degree v = 1)).card := rfl
    have hD : D.card = (univ.filter (fun v => G.degree v = 3)).card := rfl
    simp only [Nat.cast_id] at key
    omega
  -- leaves inject into degree-3 vertices
  have hinj : L.card ≤ D.card := by
    choose f hf using fun p : L => leafNbr p.1 (mem_filter.mp p.2).2
    refine card_le_card_of_injOn (fun p => if hp : p ∈ L then f ⟨p, hp⟩ else p) ?_ ?_
    · intro p hp
      rw [mem_coe] at hp
      show (if hp : p ∈ L then f ⟨p, hp⟩ else p) ∈ (D : Set V)
      rw [dif_pos hp, mem_coe, mem_filter]
      exact ⟨mem_univ _, nbr3 p _ (mem_filter.mp hp).2 (hf ⟨p, hp⟩).1⟩
    · intro p hp q hq hpq
      simp only [mem_coe] at hp hq
      change (if hp : p ∈ L then f ⟨p, hp⟩ else p) = (if hq : q ∈ L then f ⟨q, hq⟩ else q) at hpq
      rw [dif_pos hp, dif_pos hq] at hpq
      by_contra hne
      set x := f ⟨p, hp⟩
      have hpx := (hf ⟨p, hp⟩).1
      have hqx : G.Adj q x := by rw [hpq]; exact (hf ⟨q, hq⟩).1
      exact hB x p q hne hpx.symm hqx.symm (mem_filter.mp hp).2 (mem_filter.mp hq).2
        (nbr3 p x (mem_filter.mp hp).2 hpx)
  omega

end DiscreteGeometry
