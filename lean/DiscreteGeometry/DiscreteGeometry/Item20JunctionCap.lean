import Mathlib

namespace DiscreteGeometry.JunctionCap

open Relation

variable {V I : Type} (E : V → V → Prop) (c : V → Set I) (root : V)

def Inside (S : Set I) (x y : V) : Prop :=
  E x y ∧ c x = S ∧ c y = S

/-- Each nonempty colour has an entering edge on a root path. -/
theorem entering (h0 : c root = ∅) (mono : ∀ x y, E x y → c x ⊆ c y)
    {v : V} (path : ReflTransGen E root v) (hne : (c v).Nonempty) :
    ∃ a b i, E a b ∧ c b = c v ∧ i ∈ c b ∧ i ∉ c a := by
  induction path with
  | refl => simp [h0] at hne
  | @tail a b p e ih =>
    by_cases h : c a = c b
    · rw [← h]
      exact ih (h.symm ▸ hne)
    · have hs : ¬ c b ⊆ c a := fun h' => h (Set.Subset.antisymm (mono _ _ e) h')
      obtain ⟨i, hi, hn⟩ := Set.not_subset.mp hs
      exact ⟨a,b,i,e,rfl,hi,hn⟩

/-- A path to another vertex of the same colour passes the same cut. -/
theorem from_entry (h0 : c root = ∅) (mono : ∀ x y, E x y → c x ⊆ c y)
    (unique : ∀ a b d e i, E a b → E d e → i ∈ c b → i ∉ c a →
      i ∈ c e → i ∉ c d → b = e)
    {a b v : V} {i : I} (hab : E a b) (hi : i ∈ c b) (ha : i ∉ c a)
    (path : ReflTransGen E root v) (hv : i ∈ c v) (sub : c v ⊆ c b) :
    ReflTransGen (Inside E c (c b)) b v ∧ c v = c b := by
  induction path with
  | refl => simp [h0] at hv
  | @tail d e p edge ih =>
    by_cases hd : i ∈ c d
    · obtain ⟨r,h⟩ := ih hd ((mono _ _ edge).trans sub)
      have he := Set.Subset.antisymm sub (h ▸ mono _ _ edge : c b ⊆ c e)
      exact ⟨r.tail ⟨edge,h,he⟩, he⟩
    · have h := unique a b d e i hab edge hi ha hv hd
      subst e
      exact ⟨.refl,rfl⟩

/-- Connectedness by directed paths from a common site, for any number of cuts. -/
theorem colour_connected (h0 : c root = ∅) (mono : ∀ x y, E x y → c x ⊆ c y)
    (unique : ∀ a b d e i, E a b → E d e → i ∈ c b → i ∉ c a →
      i ∈ c e → i ∉ c d → b = e)
    (paths : ∀ v, ReflTransGen E root v)
    (v : V) (hne : (c v).Nonempty) :
    ∃ b, c b = c v ∧ ∀ w, c w = c v → ReflTransGen (Inside E c (c v)) b w := by
  obtain ⟨a,b,i,hab,hb,hi,ha⟩ := entering E c root h0 mono (paths v) hne
  refine ⟨b,hb,?_⟩
  intro w hw
  have e := hw.trans hb.symm
  rw [← hb]
  exact (from_entry E c root h0 mono unique hab hi ha (paths w)
    (by rw [e]; exact hi) e.subset).1

theorem forest_edge {x y : V} {S : Set I} (h : Inside E c S x y)
    (hne : S.Nonempty) : E x y ∧ (c x).Nonempty ∧ c y = c x := by
  exact ⟨h.1, by rw [h.2.1]; exact hne, h.2.2.trans h.2.1.symm⟩

theorem cap_cost (x y r : ℝ) (hx : x ≤ 2*r) (hy : y ≤ 2*r) :
    x+y ≤ 4*r := by linarith

theorem incompatible (L M p b : ℝ) (h : 9*p*M ≤ b*L/2)
    (hL : L ≤ 47/24) (hb : 0 < b) (hm : b ≤ 9*p*M) : False := by
  nlinarith

end DiscreteGeometry.JunctionCap
