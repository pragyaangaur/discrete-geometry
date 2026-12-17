import DiscreteGeometry.Item20DoubleCuts

namespace DiscreteGeometry.Incidence
set_option autoImplicit false

variable {α β γ : Type}

/-- A canonical representative is sufficient even when a class contains several
orbits. A rejected pair can be discarded only via a predicate valid on its orbit. -/
theorem reduce (rep : α → α) (label : α → γ) (possible rejected : α → Prop)
    (stable : ∀ a, rep (rep a) = rep a)
    (same : ∀ a, label (rep a) = label a)
    (transfer : ∀ a, possible a → possible (rep a))
    (exclude : ∀ a, rejected a → ¬ possible a)
    (a : α) (ha : possible a) :
    ∃ b, rep b = b ∧ label b = label a ∧ ¬ rejected b := by
  exact ⟨rep a, stable a, same a, fun h => exclude _ h (transfer a ha)⟩

theorem all_fibers (rep : α → α) (label : α → γ) (possible rejected : α → Prop)
    (stable : ∀ a, rep (rep a) = rep a)
    (same : ∀ a, label (rep a) = label a)
    (transfer : ∀ a, possible a → possible (rep a))
    (exclude : ∀ a, rejected a → ¬ possible a)
    (i : γ) (covered : ∀ b, rep b = b → label b = i → rejected b) :
    ∀ a, label a = i → ¬ possible a := by
  intro a hl ha
  obtain ⟨b, hb, he, hn⟩ := reduce rep label possible rejected stable same transfer exclude a ha
  exact hn (covered b hb (he.trans hl))

/-- Counting via representatives and arbitrary finite fibers. -/
theorem mass [Fintype α] [Fintype β] [DecidableEq β] (f : α → β) (w : β → ℕ) :
    ∑ b, (Finset.univ.filter (fun a => f a = b)).card * w b =
      ∑ a, w (f a) := by
  calc
    _ = ∑ b, ∑ a, if f a = b then w b else 0 := by
      apply Finset.sum_congr rfl
      intro b _
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    _ = _ := by
      rw [Finset.sum_comm]
      simp

theorem orbit_size (G X : Type) [Group G] [MulAction G X] [Fintype G]
    (x : X) [Fintype (MulAction.orbit G x)] [Fintype (MulAction.stabilizer G x)] :
    Fintype.card (MulAction.orbit G x) * Fintype.card (MulAction.stabilizer G x) =
      Fintype.card G := by
  exact MulAction.card_orbit_mul_card_stabilizer_eq_card_group G x

open DoubleCuts

/-- The leaf gradient dotted with the displacement from the competing
attachment to the parent is an oriented tetrahedral determinant. -/
theorem leaf_identity (a b p c d : Fin 3 → ℝ) :
    bracket a b (p-a) + bracket b p (p-a) + bracket p c (p-a) +
      bracket c d (p-a) + bracket d a (p-a) =
    bracket (a-d) (c-d) (p-d) := by
  simp only [bracket, Pi.sub_apply]
  ring

theorem leaf_obstruction (a b p c d : Fin 3 → ℝ)
    (attach : 0 ≤ bracket a b (p-a) + bracket b p (p-a) + bracket p c (p-a) +
      bracket c d (p-a) + bracket d a (p-a))
    (link : bracket (a-d) (c-d) (p-d) < 0) : False := by
  rw [leaf_identity] at attach
  exact link.not_ge attach

end DiscreteGeometry.Incidence
