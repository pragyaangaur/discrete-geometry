import Mathlib

/-! First variation bounds at the corners of an odd polygon zigzag. -/
namespace DiscreteGeometry.OddFixed
open Real

lemma force_left (a b : ℝ) :
    cos a - sin b*sin (a+b) = cos b*cos (a+b) := by
  have h := cos_sub (a+b) b
  rw [add_sub_cancel_right] at h
  linarith

lemma force_right (a b : ℝ) :
    cos a + sin b*sin (a-b) = cos b*cos (a-b) := by
  have h := cos_add (a-b) b
  rw [sub_add_cancel] at h
  linarith

lemma force_reversed (a b : ℝ) :
    cos a - sin b*sin (a+b) + sin b*sin (a-b) = cos (2*b)*cos a := by
  rw [sin_add, sin_sub, cos_two_mul]
  linear_combination -2*cos a * sin_sq_add_cos_sq b

lemma parity_interval (s : ℝ) (p q r : ℝ) :
    s^2*(p-q) + s^2*(q-r) = s^2*(p-r) := by ring

lemma reversed_penalty {s x : ℝ} (h : -1 ≤ x) :
    -s^2 ≤ s^2*x := by nlinarith [mul_nonneg (sq_nonneg s) (show 0 ≤ x+1 by linarith)]

lemma residue_gap {s : ℝ} (hs : 0 < s) (hu : s ≤ 31/100) :
    0 < s^2/(1-2*s^2) ∧ s^2/(1-2*s^2) < s ∧
    s^2/(1-2*s^2) ≤ 12/100 := by
  have hp : 0 < 1-2*s^2 := by nlinarith
  refine ⟨by positivity, (div_lt_iff₀ hp).mpr ?_, (div_le_iff₀ hp).mpr ?_⟩
  · have h : s < 1-2*s^2 := by nlinarith
    nlinarith [mul_lt_mul_of_pos_left h hs]
  · nlinarith

lemma branch_margin {s c D : ℝ} (hs : 0 ≤ s) (hu : s ≤ 31/100)
    (hc : 0 ≤ c) (he : c^2+s^2=1) (hd : D ≤ 12/100) :
    2*s*c+2*s*D+(s^2+D) < c^2 := by
  have h : 2*s*c ≤ 60/100 := by
    by_cases hh : s ≤ 30/100
    · have h1 : c ≤ 1 := by nlinarith [sq_nonneg s]
      nlinarith [mul_le_mul_of_nonneg_left h1 hs]
    · have h1 : c ≤ 96/100 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h1 hs]
  nlinarith [mul_le_mul_of_nonneg_left hd hs]

lemma contact_gain {s D : ℝ} (hs : 0 < s) (hd : D < s) : s*D < s^2 := by
  nlinarith [mul_lt_mul_of_pos_left hd hs]

lemma terminal_loss {s D : ℝ} (h : 0 ≤ D) :
    0 ≤ s^2+D := by positivity

lemma first_variation (k c m s t : ℝ) (hk : k ≠ 0) (hs : s ≠ 0) :
    2*k*c^3/s*(m-t/(2*k))^2 =
      2*k*c^3/s*m^2 - 2*c*m/s*c^2*t + c^3*t^2/(2*k*s) := by
  field_simp
  ring

lemma block_balance (k N b : ℝ) (hk : k ≠ 0) :
    k*((N-b)/(2*k))+b/2=N/2 := by field_simp; ring

lemma projection (s c : ℝ) (hs : 0 ≤ s) (hu : s ≤ 31/100)
    (hc : 0 ≤ c) (he : s^2+c^2 = 1) :
    1 < (2*c-2*s)*(1-2*s^2) := by
  have hp : 95/100 ≤ c := by nlinarith
  have h : 80/100 ≤ 1-2*s^2 := by nlinarith
  have ht : 128/100 ≤ 2*c-2*s := by linarith
  linarith [mul_le_mul ht h (by norm_num) (by linarith)]

end DiscreteGeometry.OddFixed
