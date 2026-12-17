import Mathlib.Tactic

/-! Layer estimates for excess ten and eleven. -/
namespace DiscreteGeometry.SmallExcess

/-- If a rectangle is contained in a cut layer, x,y are the width losses.
The three outcomes give a two-cell strip, a three-cell strip or a singleton. -/
theorem inside_cases (p q x y : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (ha : 2 ≤ p+x) (hb : 2 ≤ q+y) (hlt : 0 < x+y)
    (hbgt : 2*((p+x)*(q+y)-p*q) + (p*y+q*x) ≤ 9) :
    ((x=0 ∨ y=0) ∧ ((p+x)*(q+y) = p*q+2 ∨ (p+x)*(q+y) = p*q+3)) ∨
    (p=1 ∧ q=1 ∧ x=1 ∧ y=1) := by
  have he : (p+x)*(q+y) = p*q + p*y + q*x + x*y := by ring
  by_cases hx : x=0
  · subst x
    have hy : 1 ≤ y := by omega
    have := Nat.mul_le_mul ha hy
    left
    constructor
    · simp
    rw [he] at hbgt ⊢
    simp at this hbgt ⊢
    omega
  by_cases hy : y=0
  · subst y
    have hx' : 1 ≤ x := by omega
    have := Nat.mul_le_mul hb hx'
    left
    constructor
    · simp
    rw [he] at hbgt ⊢
    simp at this hbgt ⊢
    omega
  have h1 := Nat.mul_le_mul hp (show 1 ≤ y by omega)
  have h2 := Nat.mul_le_mul hq (show 1 ≤ x by omega)
  have h3 := Nat.mul_le_mul (show 1 ≤ x by omega) (show 1 ≤ y by omega)
  have h4 := Nat.mul_le_mul (le_refl p) (show 1 ≤ y by omega)
  have h5 := Nat.mul_le_mul (le_refl q) (show 1 ≤ x by omega)
  have h6 := Nat.mul_le_mul hp (le_refl y)
  have h7 := Nat.mul_le_mul hq (le_refl x)
  simp at h1 h2 h3 h4 h5 h6 h7
  omega

theorem outer_strip (a b x y : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hlt : 0 < x+y)
    (h : 2*((a+x)*(b+y)-a*b)+1+(a*y+b*x+1) ≤ 8) :
    (a+x)*(b+y)=a*b+2 ∧ a*y+b*x=2 ∧ x+y=1 := by
  have he : (a+x)*(b+y)=a*b+a*y+b*x+x*y := by ring
  have h1 := Nat.mul_le_mul ha (le_refl y)
  have h2 := Nat.mul_le_mul hb (le_refl x)
  by_cases hx : x=0
  · subst x
    simp only [Nat.zero_add, Nat.add_zero, Nat.zero_mul, Nat.mul_zero] at *
    omega
  by_cases hy : y=0
  · subst y
    simp only [Nat.zero_add, Nat.add_zero, Nat.zero_mul, Nat.mul_zero] at *
    omega
  omega

/-- An attained layer bound requires concavity of the support function on
three consecutive section planes. It cannot rise after a flat step. -/
theorem no_late_rise (S : ℝ → ℝ) (z : ℝ)
    (h : ConcaveOn ℝ (Set.Icc z (z+2)) S)
    (hflat : S z = S (z+1)) : S (z+2) ≤ S (z+1) := by
  have hmid := h.2 (show z ∈ Set.Icc z (z+2) from ⟨le_rfl, by linarith⟩)
    (show z+2 ∈ Set.Icc z (z+2) from ⟨by linarith,le_rfl⟩)
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num)
    (by norm_num)
  simp only [smul_eq_mul] at hmid
  rw [show (1:ℝ)/2*z+1/2*(z+2) = z+1 by ring] at hmid
  linarith

end DiscreteGeometry.SmallExcess
