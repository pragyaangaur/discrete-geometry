import Mathlib.Tactic

/-! The balanced threshold and the seven supporting half-planes for the
alternating path obstruction. t is the negative first lattice coordinate. -/
namespace DiscreteGeometry.Junctions

theorem ceiling (m a : ℤ) (hm : 12 ≤ m) (ha : 3*a ≤ m+2) :
    2*a ≤ m-3 ∧ (2*a = m-3 → m = 13 ∧ a = 5) := by omega

theorem tripod (l r s : ℕ) (parity : l%2 + r%2 + s%2 ≤ 2) :
    l+r+s-2 ≤ 2*(l/2+r/2+s/2) := by omega

theorem saturation (m a d l r u v : ℕ)
    (hm : 12 ≤ m) (ha : 3*a ≤ m+2)
    (size : m = d+l+r+u+v) (odd : d%2 = 1)
    (dense : d/2+1+l/2+r/2+u/2+v/2 ≤ a) :
    m = 13 ∧ a = 5 ∧ l%2 = 1 ∧ r%2 = 1 ∧ u%2 = 1 ∧ v%2 = 1 := by omega

def inside (a b t h : ℤ) : Prop :=
  0 ≤ h ∧ t ≤ h ∧ (a+b)*(t-1) ≤ b*(h-1) ∧ t ≤ b+1 ∧
  h ≤ (a+1)*(t+1) ∧ b*(h-a-1) ≤ (b+1)*t ∧ h ≤ a+b+2

def envelope (a b t h : ℤ) : Prop :=
  (t = -1 ∧ h = 0) ∨ (t = 0 ∧ 0 ≤ h ∧ h ≤ a+1) ∨
  (t = 1 ∧ 1 ≤ h ∧ h ≤ a+2) ∨
  (1 ≤ t ∧ t ≤ b+1 ∧ a+t ≤ h ∧ h ≤ a+t+1) ∨ (t = b ∧ h = a+b+2)

theorem containment {a b t h : ℤ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hv : envelope a b t h) : inside a b t h := by
  have hab : 1 ≤ a*b := by nlinarith
  unfold inside
  rcases hv with ⟨rfl,rfl⟩ | ⟨rfl,h₀,h₁⟩ | ⟨rfl,h₀,h₁⟩ |
    ⟨ht,ht',h₀,h₁⟩ | ⟨rfl,rfl⟩
  · and_intros <;> nlinarith
  · have x := mul_le_mul_of_nonneg_left h₀ (by omega : 0 ≤ b)
    have y := mul_le_mul_of_nonneg_left h₁ (by omega : 0 ≤ b)
    and_intros <;> nlinarith
  · have x := mul_le_mul_of_nonneg_left h₀ (by omega : 0 ≤ b)
    have y := mul_le_mul_of_nonneg_left h₁ (by omega : 0 ≤ b)
    and_intros <;> nlinarith
  · have x := mul_le_mul_of_nonneg_left h₀ (by omega : 0 ≤ b)
    have y := mul_le_mul_of_nonneg_left h₁ (by omega : 0 ≤ b)
    have z := mul_le_mul_of_nonneg_left ht' (by omega : 0 ≤ a)
    and_intros <;> nlinarith
  · and_intros <;> nlinarith

def up (a b t h : ℤ) : Prop :=
  envelope a b t h ∧ envelope a b (t-1) h ∧ envelope a b t (h+1)

def down (a b t h : ℤ) : Prop :=
  envelope a b (t-1) h ∧ envelope a b (t-1) (h+1) ∧ envelope a b t (h+1)

theorem ends {a b : ℤ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    up a b 0 0 ∧ down a b 1 0 ∧ up a b (b+1) (a+b+1) ∧
    down a b (b+1) (a+b+1) := by
  unfold up down envelope
  omega

theorem first {a b j : ℤ} (hj : 1 ≤ j) (hj' : j ≤ a) (hb : 1 ≤ b) :
    up a b 1 j ∧ down a b 1 j := by
  unfold up down envelope
  omega

theorem second {a b j : ℤ} (ha : 1 ≤ a) (hj : 1 ≤ j) (hj' : j ≤ b) :
    up a b j (a+j) ∧ down a b (j+1) (a+j) := by
  unfold up down envelope
  omega

end DiscreteGeometry.Junctions
