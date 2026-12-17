import Mathlib.Tactic

/-! Numeric interval arguments for the polyhex spectrum constructions. -/
namespace DiscreteGeometry.HexBands

theorem cuts (b g : ℤ) (hb : 11 ≤ b) (hl : 19 ≤ g) (hu : g ≤ 3*b+2) :
    (∃ u : ℤ, 1 ≤ u ∧ u ≤ b ∧ g = 3*u+2) ∨
    (∃ v : ℤ, 1 ≤ v ∧ 1+v ≤ b ∧ g = 3*(1+v)+4) ∨
    (∃ v : ℤ, 1 ≤ v ∧ 2+v ≤ b ∧ g = 3*(4+v)+6) := by
  by_cases h : g % 3 = 2
  · exact Or.inl ⟨g/3, by omega⟩
  by_cases k : g % 3 = 1
  · exact Or.inr (Or.inl ⟨g/3-2, by omega⟩)
  · exact Or.inr (Or.inr ⟨g/3-6, by omega⟩)

def score (a b c : ℤ) := 3*(a*b+a*c+b*c)+6+6*(a+b+c)+2*b

theorem overlap (a b c : ℤ) (hc : 6 ≤ c) (hb : c ≤ b) :
    score a b c - (3*b+2) ≤ score a (b+1) (c-1) - 19 + 1 ∧
    score a (b+1) (c-1) < score a b c := by
  unfold score
  constructor <;> linarith

theorem endpoint (n : ℤ) :
    score 5 (n-12) 6 - (3*(n-12)+2) = 38*n-296 := by
  unfold score
  ring

theorem top (g l : ℤ) (hl : l = 1 ∨ l = 3) (hg : 0 ≤ g) (hu : g ≤ 18)
    (hx : l = 3 → g ≠ 1) :
    ∃ d : ℤ, 0 ≤ d ∧ d ≤ 9 ∧ (g = 2*d ∨ g = l+2*d) := by
  by_cases h : g % 2 = 0
  · exact ⟨g/2, by omega⟩
  · exact ⟨(g-l)/2, by omega⟩

theorem discriminant (L V j : ℤ)
    (h : (L-2)^2 < 2*V+4+10*j) (hl : 86 ≤ L) :
    7*((L+4)^2-2*V-4-10*j) < L^2 := by
  nlinarith [mul_nonneg (show 0 ≤ L-86 by omega) (show 0 ≤ L+2 by omega)]

theorem boundary (L V n j : ℤ)
    (h : (L-2)^2 < 2*V+4+10*j) (hj : j ≤ 1)
    (hv : V < 38*n-296) (hn : 100 ≤ n) : L ≤ n := by
  by_contra! hh
  nlinarith [mul_nonneg (show 0 ≤ n-100 by omega) (show 0 ≤ n by omega),
    mul_nonneg (show 0 ≤ L-n-1 by omega) (show 0 ≤ L+n-3 by omega)]

end DiscreteGeometry.HexBands
