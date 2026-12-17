import Mathlib.Tactic

/-! Conjecture A: abstract descent from local leaf and strip laws.
The laws are hypotheses, not formalized geometric theorems. -/
namespace DiscreteGeometry.Monotone

/-- The two designated positive classes are encoded by Bool.  In a domino
the outer edge has label k and the inner edge has label !k. -/
structure State where
  size : ℕ
  leaves : ℕ
  color : Fin leaves → Bool
  dom : Fin leaves → Prop
  k : Fin leaves → Bool
  height : Fin leaves → ℤ
  b : Bool → ℕ
  third : ℕ
  d : Bool → ℕ
  branches : Bool → ℕ
  delta : Fin leaves → ℕ

abbrev Leaf (s : State) := Fin s.leaves

def Bad (s : State) := 0 < s.b true ∧ 0 < s.b false

def Single (s : State) (c : Bool) := ∀ p : Leaf s, s.color p = c

def after (s : State) (p : Leaf s) := s.b (s.k p) + s.delta p - 1

/-- Crossing signs taken along the path from the first leaf to the last.
A repeated class line is equivalent on a path to using both signs. -/
def Mixed (w : List Bool) : Prop := true ∈ w ∧ false ∈ w

theorem prepend (w : List Bool) (t : Bool) (ht : t ∈ w) :
    Mixed (t :: w) ↔ Mixed w := by
  cases t <;> simp [Mixed, ht]

structure Laws (s : State) : Prop where
  two : 2 ≤ s.leaves
  sum : s.d true + s.d false = s.b true + s.b false + s.third
  bound : ∀ p : Leaf s, s.d (s.color p) ≤ s.b true ∨
    s.d (s.color p) ≤ s.b false ∨ s.d (s.color p) ≤ s.third
  dichotomy : (∃ p : Leaf s, s.dom p) ∨ ∃ c, s.d c = 0
  monoCount : ∀ c, Single s c → s.branches (!c) + 1 ≤ 1
  neighbor : ∀ p : Leaf s, ¬s.dom p → 0 < s.branches (!(s.color p))
  thirdZero : ∀ p : Leaf s, s.dom p → s.third = 0
  leafIneq : ∀ p : Leaf s, s.dom p →
    s.d (s.color p) + 1 ≤ s.b (s.k p) + s.delta p
  strict : ∀ p q : Leaf s, s.dom p → s.dom q → p ≠ q →
    s.color p = s.color q → s.k p = s.k q → s.height p > s.height q
  path : ∀ p q : Leaf s, s.leaves = 2 → p ≠ q → s.dom p → s.dom q →
    s.color p = s.color q → s.k p ≠ s.k q →
    ∃ w : List Bool, ∃ t : Bool, t ∈ w ∧
      (0 < s.b (s.k p) ↔ Mixed (t :: w)) ∧ (0 < after s p ↔ Mixed w)

theorem one_color {s : State} (h : Laws s) (hb : Bad s)
    (c : Bool) (hd : s.d c = 0) : Single s c := by
  intro p
  have h1 := h.bound p
  have h2 := h.sum
  unfold Bad at hb
  cases c <;> cases e : s.color p <;> simp_all only [Bool.false_eq_true,
    Bool.true_eq_false, not_false_eq_true] <;> omega

theorem all_dom {s : State} (h : Laws s) (c : Bool) (hc : Single s c)
    (p : Leaf s) : s.dom p := by
  by_contra hn
  have hp := h.neighbor p hn
  rw [hc p] at hp
  have := h.monoCount c hc
  omega

theorem survives {s : State} (h : Laws s) (hb : Bad s) :
    ∃ p : Leaf s, s.dom p ∧ 0 < after s p := by
  by_contra! hn
  have hs : ∃ c, s.d c = 0 := by
    rcases h.dichotomy with ⟨p,hp⟩ | hx
    · have hu := hn p hp
      unfold after at hu
      have := h.leafIneq p hp
      exact ⟨s.color p, by omega⟩
    · exact hx
  obtain ⟨c,hd⟩ := hs
  have hc := one_color h hb c hd
  have hh := all_dom h c hc
  have inj : Function.Injective s.k := by
    intro p q he
    by_contra hne
    have ht := h.strict p q (hh p) (hh q) hne ((hc p).trans (hc q).symm) he
    have hu := h.strict q p (hh q) (hh p) (Ne.symm hne) ((hc q).trans (hc p).symm) he.symm
    omega
  have hl := Fintype.card_le_of_injective s.k inj
  simp [Leaf] at hl
  have h2 := h.two
  let p : Leaf s := ⟨0, by omega⟩
  let q : Leaf s := ⟨1, by omega⟩
  have ne : p ≠ q := by simp [p,q]
  obtain ⟨w,t,ht,hfirst,hlast⟩ := h.path p q (by omega) ne (hh p) (hh q)
    ((hc p).trans (hc q).symm) (fun e => ne (inj e))
  have hpos : 0 < s.b (s.k p) := by
    cases s.k p
    · exact hb.2
    · exact hb.1
  exact (not_lt.mpr (hn p (hh p))) (hlast.mpr ((prepend w t ht).mp (hfirst.mp hpos)))

/-- R is a family closed under the indicated arithmetic updates for
pendant dominoes. Only the two selected defects need be tracked. -/
theorem descent (R : State → Prop)
    (laws : ∀ s, R s → Bad s → Laws s)
    (trim : ∀ s, R s → Bad s → ∀ p : Leaf s, s.dom p →
      ∃ u, R u ∧ u.size < s.size ∧ u.b (s.k p) = after s p ∧
        u.b (!(s.k p)) = s.b (!(s.k p))) (s : State) (hs : R s) : ¬ Bad s := by
  intro hb
  induction s using (measure State.size).wf.induction with
  | h s ih =>
    obtain ⟨p,hp,hpos⟩ := survives (laws s hs hb) hb
    obtain ⟨u,hu,hl,hk,hj⟩ := trim s hs hb p hp
    apply ih u hl hu
    unfold Bad at *
    cases he : s.k p <;> rw [he] at hk hj <;> simp at hj <;> omega

end DiscreteGeometry.Monotone
