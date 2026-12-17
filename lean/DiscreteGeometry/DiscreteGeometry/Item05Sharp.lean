import Mathlib.Tactic

/-! Comparison of apex slacks using a disjoint deletion.
The geometric identification of the step lists is external. -/
namespace DiscreteGeometry.Sharp

/-- Each step is labelled relative to the distinguished leaf. -/
structure Step where
  sameColor : Bool
  sameClass : Bool
  loss : ℕ

def Safe (s : Step) : Prop :=
  s.sameColor = true → s.sameClass = true → s.loss = 0

def change (s : Step) : ℤ :=
  (if s.sameClass then (s.loss : ℤ) else 0) -
  (if s.sameColor then 0 else (s.loss : ℤ))

theorem safe_step (s : Step) (h : Safe s) : change s ≤ 0 := by
  rcases s with ⟨c,k,l⟩
  cases c <;> cases k <;> simp [Safe, change] at * <;> omega

theorem safe_sum (L : List Step) (h : ∀ s ∈ L, Safe s) :
    (L.map change).sum ≤ 0 := by
  induction L with
  | nil => simp
  | cons s L ih =>
    have hs := safe_step s (h s (by simp))
    have ht := ih (fun t ht => h t (by simp [ht]))
    simp only [List.map_cons, List.sum_cons]
    omega

theorem free_side (left right : ℕ) (h : 1 + left + right ≤ 2) :
    left = 0 ∨ right = 0 := by omega

theorem compare (L : List Step) (h : ∀ s ∈ L, Safe s)
    (A B K K' u v : ℤ)
    (hp : A = K - u) (hq : B = K' - v)
    (hm : B ≤ A) (hu : K - K' = (L.map change).sum) :
    u ≤ v := by
  have := safe_sum L h
  omega

/-- Induction interface: every non-base leaf has a smaller comparison. -/
theorem sharp {α : Type} (size : α → ℕ) (slack : α → ℤ)
    (nn : ∀ p, 0 ≤ slack p)
    (step : ∀ p, slack p = 0 ∨
      ∃ (q : α) (L : List Step) (A B K K' : ℤ), size q < size p ∧
      (∀ s ∈ L, Safe s) ∧ A = K - slack p ∧ B = K' - slack q ∧
      B ≤ A ∧ K - K' = (L.map change).sum) (p : α) : slack p = 0 := by
  induction p using (measure size).wf.induction with
  | h p ih =>
    rcases step p with h | ⟨q,L,A,B,K,K',hs,hl,ha,hb,hm,hu⟩
    · exact h
    · have := compare L hl A B K K' _ _ ha hb hm hu
      exact le_antisymm (this.trans (ih q hs).le) (nn p)

theorem edge_tight (u v H : ℤ) (hu : 0 < u) (hv : 0 < v)
    (hp : -v ≤ H) (hq : -u ≤ H) :
    max 0 (-H) = min u v ↔ H = -v ∨ H = -u := by omega

end DiscreteGeometry.Sharp
