import Mathlib.Tactic

/-! Bounds for the compression of saturated lattice sets and lifting the finite table. -/
namespace DiscreteGeometry.Compression

theorem ramp (L r : ℚ) (hr : 0 < r) : r * (L / r / 2) = L / 2 := by
  field_simp

theorem bad_layers (M D missed bad : ℕ)
    (hc : bad ≤ D + missed) (hm : 3 * D + 3 * missed ≤ M) :
    bad ≤ M / 3 := by omega

theorem full_pair (M H bad : ℕ) (hb : bad ≤ M / 3) (hh : M / 3 + 1 < H) :
    2 ≤ H - bad := by omega

theorem shorten (a b h N V : ℤ) :
    (V - 6 * a * b) - 6 * (N - a * b) = V - 6 * N ∧
    a * b * (h - 1) - (N - a * b) = a * b * h - N := by
  constructor <;> ring

def Rule (n : ℕ) : Prop :=
  (∃ a b c : ℕ, 2 ≤ a ∧ 3 ≤ b ∧ 3 ≤ c ∧ n + 3 = a*b*c) ∨
  (∃ a b c : ℕ, (a = 2 ∨ a = 3) ∧ 2 ≤ b ∧ 2 ≤ c ∧ n + 4 = a*b*c) ∨
  4 ∣ n + 5 ∨ 9 ∣ n + 5 ∨ 6 ∣ n + 7

/-- Rows grouped by total missing sites, including the unfilled sites. -/
def Rows (a b c s : ℕ) : Prop :=
  (s = 3 ∧ b ≥ 3) ∨ (s = 4 ∧ a ≤ 3) ∨
  (s = 5 ∧ ((a = 2 ∧ (b = 2 ∨ b = 4)) ∨ (a = 3 ∧ b = 3) ∨
    (a = 2 ∧ b = 3 ∧ (c = 3 ∨ c = 4)))) ∨
  (s = 7 ∧ a = 2 ∧ b = 3)

theorem lift_rows (a b c s n : ℕ) (ha : 2 ≤ a) (hb : a ≤ b) (hc : b ≤ c)
    (he : n + s = a*b*c) (ht : Rows (min a 5) (min b 5) (min c 5) s) :
    Rule n := by
  unfold Rule
  rcases ht with ⟨hs, h⟩ | ⟨hs, h⟩ | ⟨hs, h⟩ | ⟨hs, h, j⟩
  · subst s
    exact Or.inl ⟨a,b,c,ha,by omega,by omega,he⟩
  · subst s
    exact Or.inr (Or.inl ⟨a,b,c,by omega,by omega,by omega,he⟩)
  · subst s
    right; right
    rw [he]
    rcases h with ⟨i, j | j⟩ | ⟨i,j⟩ | ⟨i,j,k | k⟩
    all_goals
      have ia : a = 2 ∨ a = 3 := by omega
      rcases ia with rfl | rfl <;> try omega
    all_goals
      have ib : b = 2 ∨ b = 3 ∨ b = 4 := by omega
      rcases ib with rfl | rfl | rfl <;> omega
  · subst s
    have ia : a = 2 := by omega
    have ib : b = 3 := by omega
    right; right; right; right
    rw [he, ia, ib]
    exact ⟨c,rfl⟩

end DiscreteGeometry.Compression
