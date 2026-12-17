import Mathlib.Tactic

/-! Arithmetic spectrum of the nineteen templates. -/
namespace DiscreteGeometry.Nineteen

def allowed (a b c r : ℕ) : Prop :=
  (r = 4 ∧ b ≥ 3) ∨ (r = 5 ∧ a ≤ 3) ∨
  (r = 6 ∧ ((a = 2 ∧ b ≤ 4) ∨ (a = 3 ∧ b = 3))) ∨
  (r = 7 ∧ ((a = 2 ∧ (b = 3 ∨ b = 5)) ∨ (a = 3 ∧ b = 3) ∨
    (a = 2 ∧ (b = 2 ∨ b = 4) ∧ c = 5))) ∨
  (r = 8 ∧ a = 2 ∧ b = 3) ∨
  (r = 9 ∧ a = 2 ∧ (b = 4 ∨ (b = 3 ∧ c ≤ 4)))

instance (a b c r : ℕ) : Decidable (allowed a b c r) := by
  unfold allowed
  infer_instance

def occurs (n : ℕ) : Prop :=
  ∃ a b c r : ℕ, 2 ≤ a ∧ a ≤ b ∧ b ≤ c ∧ 3 ≤ c ∧ n + r = a*b*c ∧ allowed a b c r

theorem cap (a b c r : ℕ) :
    allowed (min a 7) (min b 7) (min c 7) r ↔ allowed a b c r := by
  have ha2 : min a 7 = 2 ↔ a = 2 := by omega
  have ha3 : min a 7 = 3 ↔ a = 3 := by omega
  have hb2 : min b 7 = 2 ↔ b = 2 := by omega
  have hb3 : min b 7 = 3 ↔ b = 3 := by omega
  have hb4 : min b 7 = 4 ↔ b = 4 := by omega
  have hb5 : min b 7 = 5 ↔ b = 5 := by omega
  have hc5 : min c 7 = 5 ↔ c = 5 := by omega
  have hbG : min b 7 ≥ 3 ↔ b ≥ 3 := by omega
  have haL : min a 7 ≤ 3 ↔ a ≤ 3 := by omega
  have hbL : min b 7 ≤ 4 ↔ b ≤ 4 := by omega
  have hcL : min c 7 ≤ 4 ↔ c ≤ 4 := by omega
  simp only [allowed, ha2, ha3, hb2, hb3, hb4, hb5, hc5, hbG, haL, hbL, hcL]

theorem size_bound (a b c : ℕ) (ha : 2 ≤ a) (hb : a ≤ b) (hc : b ≤ c)
    (h : a*b*c ≤ 150) : a ≤ 5 ∧ b ≤ 8 := by
  constructor
  · by_contra! e
    have : 6*6*6 ≤ a*b*c := Nat.mul_le_mul (Nat.mul_le_mul e (by omega)) (by omega)
    omega
  · by_contra! e
    have : 2*9*9 ≤ a*b*c := Nat.mul_le_mul (Nat.mul_le_mul ha e) (by omega)
    omega

def miss (n : ℕ) : Prop := n = 69 ∨ n = 81 ∨ n = 117 ∨ n = 141

set_option maxHeartbeats 4000000 in
theorem excluded (n : ℕ) (hm : miss n) : ¬ occurs n := by
  rintro ⟨a,b,c,r,ha,hb,hc,hd,he,hf⟩
  unfold miss at hm
  have hr : r ≤ 9 := by unfold allowed at hf; omega
  obtain ⟨hu,hv⟩ := size_bound a b c ha hb hc (by omega)
  have hl : 2 ≤ b := by omega
  interval_cases a <;> interval_cases b <;> unfold allowed at hf <;> omega

set_option maxHeartbeats 4000000 in
theorem spectrum (n : ℕ) (h : 12 ≤ n) (k : n ≤ 143) : occurs n ↔ ¬ miss n := by
  refine ⟨fun ho hm => excluded n hm ho, ?_⟩
  intro hm
  interval_cases n
  · exact ⟨2, 3, 3, 6, by decide⟩
  · exact ⟨2, 3, 3, 5, by decide⟩
  · exact ⟨2, 3, 3, 4, by decide⟩
  · exact ⟨2, 2, 5, 5, by decide⟩
  · exact ⟨2, 3, 4, 8, by decide⟩
  · exact ⟨2, 3, 4, 7, by decide⟩
  · exact ⟨2, 2, 6, 6, by decide⟩
  · exact ⟨2, 2, 6, 5, by decide⟩
  · exact ⟨2, 3, 4, 4, by decide⟩
  · exact ⟨3, 3, 3, 6, by decide⟩
  · exact ⟨3, 3, 3, 5, by decide⟩
  · exact ⟨3, 3, 3, 4, by decide⟩
  · exact ⟨2, 3, 5, 6, by decide⟩
  · exact ⟨2, 3, 5, 5, by decide⟩
  · exact ⟨2, 3, 5, 4, by decide⟩
  · exact ⟨2, 2, 8, 5, by decide⟩
  · exact ⟨2, 4, 4, 4, by decide⟩
  · exact ⟨2, 3, 6, 7, by decide⟩
  · exact ⟨2, 2, 9, 6, by decide⟩
  · exact ⟨2, 2, 9, 5, by decide⟩
  · exact ⟨2, 3, 6, 4, by decide⟩
  · exact ⟨2, 4, 5, 7, by decide⟩
  · exact ⟨2, 2, 10, 6, by decide⟩
  · exact ⟨2, 2, 10, 5, by decide⟩
  · exact ⟨2, 4, 5, 4, by decide⟩
  · exact ⟨2, 3, 7, 5, by decide⟩
  · exact ⟨2, 3, 7, 4, by decide⟩
  · exact ⟨2, 2, 11, 5, by decide⟩
  · exact ⟨3, 3, 5, 5, by decide⟩
  · exact ⟨3, 3, 5, 4, by decide⟩
  · exact ⟨2, 2, 12, 6, by decide⟩
  · exact ⟨2, 2, 12, 5, by decide⟩
  · exact ⟨2, 3, 8, 4, by decide⟩
  · exact ⟨2, 5, 5, 5, by decide⟩
  · exact ⟨2, 5, 5, 4, by decide⟩
  · exact ⟨2, 2, 13, 5, by decide⟩
  · exact ⟨2, 3, 9, 6, by decide⟩
  · exact ⟨2, 3, 9, 5, by decide⟩
  · exact ⟨2, 3, 9, 4, by decide⟩
  · exact ⟨2, 2, 14, 5, by decide⟩
  · exact ⟨2, 4, 7, 4, by decide⟩
  · exact ⟨2, 3, 10, 7, by decide⟩
  · exact ⟨2, 2, 15, 6, by decide⟩
  · exact ⟨2, 2, 15, 5, by decide⟩
  · exact ⟨2, 3, 10, 4, by decide⟩
  · exact ⟨3, 3, 7, 6, by decide⟩
  · exact ⟨3, 3, 7, 5, by decide⟩
  · exact ⟨3, 3, 7, 4, by decide⟩
  · exact ⟨2, 4, 8, 4, by decide⟩
  · exact ⟨2, 3, 11, 5, by decide⟩
  · exact ⟨2, 3, 11, 4, by decide⟩
  · exact ⟨2, 2, 17, 5, by decide⟩
  · exact ⟨2, 3, 12, 8, by decide⟩
  · exact ⟨2, 5, 7, 5, by decide⟩
  · exact ⟨2, 5, 7, 4, by decide⟩
  · exact ⟨2, 2, 18, 5, by decide⟩
  · exact ⟨2, 3, 12, 4, by decide⟩
  · exfalso; apply hm; unfold miss; omega
  · exact ⟨3, 5, 5, 5, by decide⟩
  · exact ⟨3, 5, 5, 4, by decide⟩
  · exact ⟨2, 3, 13, 6, by decide⟩
  · exact ⟨2, 3, 13, 5, by decide⟩
  · exact ⟨2, 3, 13, 4, by decide⟩
  · exact ⟨2, 2, 20, 5, by decide⟩
  · exact ⟨2, 4, 10, 4, by decide⟩
  · exact ⟨3, 3, 9, 4, by decide⟩
  · exact ⟨2, 2, 21, 6, by decide⟩
  · exact ⟨2, 2, 21, 5, by decide⟩
  · exact ⟨2, 3, 14, 4, by decide⟩
  · exfalso; apply hm; unfold miss; omega
  · exact ⟨2, 2, 22, 6, by decide⟩
  · exact ⟨2, 2, 22, 5, by decide⟩
  · exact ⟨2, 4, 11, 4, by decide⟩
  · exact ⟨2, 3, 15, 5, by decide⟩
  · exact ⟨2, 3, 15, 4, by decide⟩
  · exact ⟨2, 2, 23, 5, by decide⟩
  · exact ⟨2, 3, 16, 8, by decide⟩
  · exact ⟨2, 3, 16, 7, by decide⟩
  · exact ⟨2, 2, 24, 6, by decide⟩
  · exact ⟨2, 2, 24, 5, by decide⟩
  · exact ⟨2, 3, 16, 4, by decide⟩
  · exact ⟨2, 7, 7, 5, by decide⟩
  · exact ⟨2, 7, 7, 4, by decide⟩
  · exact ⟨3, 3, 11, 4, by decide⟩
  · exact ⟨2, 5, 10, 4, by decide⟩
  · exact ⟨2, 3, 17, 5, by decide⟩
  · exact ⟨2, 3, 17, 4, by decide⟩
  · exact ⟨2, 2, 26, 5, by decide⟩
  · exact ⟨2, 4, 13, 4, by decide⟩
  · exact ⟨3, 5, 7, 4, by decide⟩
  · exact ⟨2, 2, 27, 6, by decide⟩
  · exact ⟨2, 2, 27, 5, by decide⟩
  · exact ⟨2, 3, 18, 4, by decide⟩
  · exact ⟨2, 5, 11, 5, by decide⟩
  · exact ⟨2, 5, 11, 4, by decide⟩
  · exact ⟨2, 2, 28, 5, by decide⟩
  · exact ⟨2, 4, 14, 4, by decide⟩
  · exact ⟨2, 3, 19, 5, by decide⟩
  · exact ⟨2, 3, 19, 4, by decide⟩
  · exact ⟨2, 2, 29, 5, by decide⟩
  · exact ⟨3, 3, 13, 5, by decide⟩
  · exact ⟨3, 3, 13, 4, by decide⟩
  · exact ⟨2, 2, 30, 6, by decide⟩
  · exact ⟨2, 2, 30, 5, by decide⟩
  · exact ⟨2, 3, 20, 4, by decide⟩
  · exfalso; apply hm; unfold miss; omega
  · exact ⟨2, 2, 31, 6, by decide⟩
  · exact ⟨2, 2, 31, 5, by decide⟩
  · exact ⟨2, 3, 21, 6, by decide⟩
  · exact ⟨5, 5, 5, 4, by decide⟩
  · exact ⟨2, 3, 21, 4, by decide⟩
  · exact ⟨2, 2, 32, 5, by decide⟩
  · exact ⟨2, 4, 16, 4, by decide⟩
  · exact ⟨2, 5, 13, 5, by decide⟩
  · exact ⟨2, 5, 13, 4, by decide⟩
  · exact ⟨2, 2, 33, 5, by decide⟩
  · exact ⟨2, 3, 22, 4, by decide⟩
  · exact ⟨3, 3, 15, 6, by decide⟩
  · exact ⟨3, 3, 15, 5, by decide⟩
  · exact ⟨3, 3, 15, 4, by decide⟩
  · exact ⟨2, 4, 17, 4, by decide⟩
  · exact ⟨2, 3, 23, 5, by decide⟩
  · exact ⟨2, 3, 23, 4, by decide⟩
  · exact ⟨2, 2, 35, 5, by decide⟩
  · exact ⟨2, 5, 14, 4, by decide⟩
  · exact ⟨2, 3, 24, 7, by decide⟩
  · exact ⟨2, 2, 36, 6, by decide⟩
  · exact ⟨2, 2, 36, 5, by decide⟩
  · exact ⟨2, 3, 24, 4, by decide⟩
  · exfalso; apply hm; unfold miss; omega
  · exact ⟨3, 7, 7, 5, by decide⟩
  · exact ⟨3, 7, 7, 4, by decide⟩

end DiscreteGeometry.Nineteen
