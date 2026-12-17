import Mathlib.Tactic

namespace DiscreteGeometry.Thirteen

/-- Mixed area inequality applied to a layer and its enlarged interface. -/
theorem mixed_increment (a b v : ℝ) (e : ℤ)
    (ha : 1 ≤ a) (hb : a + 3/2 ≤ b) (hm : a*b ≤ v^2)
    (hv : 0 ≤ v) (he : (e : ℝ) = 2*(v-a)) : 2 ≤ e := by
  by_contra! h
  have h1 : (e : ℝ) ≤ 1 := by exact_mod_cast (show e ≤ 1 by omega)
  have hu : v ≤ a+1/2 := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hb (show 0 ≤ a by linarith),
    mul_self_le_mul_self hv hu]

/-- Under total transverse defect at most one, active line sections are all
equal to one set except possibly at a single endpoint, where they shrink. -/
def Regular (f : ℤ → Set ℤ) : Prop :=
  ∃ (s : Set ℤ) (z : ℤ), (∀ i, f i ⊆ s) ∧
    (∀ i, (f i).Nonempty → i ≠ z → f i = s) ∧
    ((f (z-1)).Nonempty → (f (z+1)).Nonempty → f z = s)

theorem shortened_endpoint (f : ℤ → Set ℤ) (hf : Regular f) (i j : ℤ)
    (hi : (f i).Nonempty) (hd : ¬ f j ⊆ f i) :
    ¬ ((f (i-1)).Nonempty ∧ (f (i+1)).Nonempty) ∧
    ∀ k, k ≠ i → (f k).Nonempty → f j ⊆ f k := by
  obtain ⟨s,z,sub,eq,interior⟩ := hf
  have hiz : i = z := by
    by_contra h
    exact hd ((eq i hi h).symm ▸ sub j : f j ⊆ f i)
  subst z
  constructor
  · rintro ⟨hl,hr⟩
    apply hd
    rw [interior hl hr]
    exact sub j
  · intro k hk hn
    rw [eq k hn hk]
    exact sub j

theorem two_losses (g s x y : ℕ) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hs : x+y ≤ s) (hg : g = s+x*y)
    (h : 2*g+s ≤ 11) :
    x=1 ∧ y=1 ∧ ((s=2 ∧ g=3) ∨ (s=3 ∧ g=4)) := by
  have hx' := Nat.mul_le_mul (le_refl x) hy
  have hy' := Nat.mul_le_mul hx (le_refl y)
  simp at hx' hy'
  have hg4 : g ≤ 4 := by omega
  by_cases h : s = 2
  · have h1 : x = 1 := by omega
    have h2 : y = 1 := by omega
    simp [h1,h2,h] at hg ⊢
    omega
  omega

end DiscreteGeometry.Thirteen
