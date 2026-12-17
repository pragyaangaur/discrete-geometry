import Mathlib.Tactic

/-! Arithmetic of the dimension cutoff and the small-excess template tables. -/
namespace DiscreteGeometry.Templates

theorem original_bad (m M k bad filled : ℕ) (h : m = M + 6*k)
    (hf : filled ≤ M/3) (hb : bad ≤ filled + k) : bad + k ≤ m/3 := by omega

theorem budget (a b A d n : ℕ) (ha : A = 2*n + d)
    (hw : A ≤ 2*a*b) (h : 2*a*b-A+3*d ≤ 17) : a*b-n ≤ 8 := by
  rw [mul_assoc] at hw h
  omega

def Allowed16 (a b c r : ℕ) : Prop :=
  r = 3 ∨ r = 4 ∨
  (r = 5 ∧ a = 2 ∧ (b ≥ 3 ∨ c = 3)) ∨
  (r = 6 ∧ a = 2 ∧ (b = 2 ∨ b = 4 ∨ (b = 3 ∧ c ≤ 4))) ∨
  (r = 8 ∧ a = 2 ∧ b = 3 ∧ c = 3)

def Allowed17 (a b c r : ℕ) : Prop :=
  r = 3 ∨ (r = 4 ∧ a = 2) ∨ (r = 5 ∧ a ≤ 4) ∨
  (r = 6 ∧ ((a = 2 ∧ b = 2 ∧ c = 5) ∨ (a = 2 ∧ b = 4 ∧ c = 5) ∨
    (a = 3 ∧ b = 3 ∧ c = 4) ∨ (a = 2 ∧ b = 3) ∨ (a = 2 ∧ b = 5) ∨
    (a = 3 ∧ b = 4))) ∨
  (r = 7 ∧ a = 2 ∧ (b ≥ 3 ∨ c = 3)) ∨
  (r = 8 ∧ a = 2 ∧ ((b = 3 ∧ c = 4) ∨ b = 4))

theorem cap16 (a b c r : ℕ) :
    Allowed16 (min a 6) (min b 6) (min c 6) r ↔ Allowed16 a b c r := by
  have ha2 : min a 6 = 2 ↔ a = 2 := by omega
  have hb2 : min b 6 = 2 ↔ b = 2 := by omega
  have hb3 : min b 6 = 3 ↔ b = 3 := by omega
  have hb4 : min b 6 = 4 ↔ b = 4 := by omega
  have hc3 : min c 6 = 3 ↔ c = 3 := by omega
  have hbG : min b 6 ≥ 3 ↔ b ≥ 3 := by omega
  have hcL : min c 6 ≤ 4 ↔ c ≤ 4 := by omega
  simp only [Allowed16, ha2, hb2, hb3, hb4, hc3, hbG, hcL]

theorem cap17 (a b c r : ℕ) :
    Allowed17 (min a 6) (min b 6) (min c 6) r ↔ Allowed17 a b c r := by
  have ha2 : min a 6 = 2 ↔ a = 2 := by omega
  have ha3 : min a 6 = 3 ↔ a = 3 := by omega
  have hb2 : min b 6 = 2 ↔ b = 2 := by omega
  have hb3 : min b 6 = 3 ↔ b = 3 := by omega
  have hb4 : min b 6 = 4 ↔ b = 4 := by omega
  have hb5 : min b 6 = 5 ↔ b = 5 := by omega
  have hc3 : min c 6 = 3 ↔ c = 3 := by omega
  have hc4 : min c 6 = 4 ↔ c = 4 := by omega
  have hc5 : min c 6 = 5 ↔ c = 5 := by omega
  have hbG : min b 6 ≥ 3 ↔ b ≥ 3 := by omega
  have haL : min a 6 ≤ 4 ↔ a ≤ 4 := by omega
  simp only [Allowed17, ha2, ha3, hb2, hb3, hb4, hb5, hc3, hc4, hc5, hbG, haL]

theorem extend (a b c r n t : ℤ) (h : n + r = a*b*c) :
    n + a*b*t + r = a*b*(c+t) := by
  linear_combination h

end DiscreteGeometry.Templates
