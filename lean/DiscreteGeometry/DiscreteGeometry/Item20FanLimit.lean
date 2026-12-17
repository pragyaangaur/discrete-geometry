import Mathlib

namespace DiscreteGeometry.FanLimit

theorem cube_loss (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) :
    t ≤ 1 - (1-t)^3 := by
  nlinarith [mul_nonneg (mul_nonneg ht (sub_nonneg.mpr hu))
    (show 0 ≤ 2-t by linarith)]

theorem suffix_chord (B t d ε : ℝ) (hB : 0 ≤ B)
    (ht : 0 ≤ t) (hu : t ≤ 1) (hs : 2*t ≤ B)
    (h : B-ε ≤ B*(1-t)^3 + d/2 + t^2) :
    B*t ≤ d + 2*ε := by
  nlinarith [mul_le_mul_of_nonneg_left (cube_loss t ht hu) hB,
    mul_le_mul_of_nonneg_right hs ht]

theorem delete_small (B a ε : ℝ) (hB : 0 < B) (ha : 0 ≤ a)
    (hu : a ≤ 1) (h : B-ε ≤ B*(1-a)^3 + B*a/2) :
    a ≤ 2*ε/B := by
  apply (le_div_iff₀ hB).mpr
  nlinarith [mul_le_mul_of_nonneg_left (cube_loss a ha hu) hB.le]

theorem missing_mass (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (h : a+b+c=1) :
    a^3/6 + a^2*b/2 + a*c ≤ (a+c)*a := by
  have ha1 : a ≤ 1 := by linarith
  have hb1 : b ≤ 1 := by linarith
  nlinarith [mul_le_mul_of_nonneg_left ha1 (sq_nonneg a),
    mul_le_mul_of_nonneg_left hb1 (sq_nonneg a)]

theorem mesh_error (I : Type*) (s : Finset I) (v : I → ℝ)
    (m : ℝ) (hm : 0 ≤ m) (hv : ∀ i ∈ s, 0 ≤ v i ∧ v i ≤ m)
    (h : ∑ i ∈ s, v i ≤ 1) :
    ∑ i ∈ s, (v i)^2 ≤ m := by
  calc
    _ ≤ ∑ i ∈ s, m * v i := Finset.sum_le_sum fun i hi => by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (hv i hi).2 (hv i hi).1
    _ = m * ∑ i ∈ s, v i := (Finset.mul_sum _ _ _).symm
    _ ≤ m := by simpa using mul_le_mul_of_nonneg_left h hm

theorem tail_replace (f g h k B : ℝ) (ha : f+g+h=B)
    (hb : f+g+|h| ≤ B) (hc : f ≤ k) (hd : k+g+h ≤ B) :
    0 ≤ h ∧ f=k := by
  constructor <;> linarith [neg_le_abs h]

theorem touch (p q r : ℝ)
    (h : ∀ t : ℝ, p*t ≤ q*t^2+r*t^3) : p=0 := by
  have aux : ∀ a b c : ℝ, (∀ t : ℝ, a*t ≤ b*t^2+c*t^3) → a ≤ 0 := by
    intro a b c hh
    by_contra! ha
    let t := a/(a+|b|+|c|)
    have hd : 0 < a+|b|+|c| := by positivity
    have ht : 0 < t := by unfold t; positivity
    have hu : t ≤ 1 := by
      unfold t
      apply (div_le_iff₀ hd).mpr
      linarith [abs_nonneg b, abs_nonneg c]
    have he : t*(a+|b|+|c|)=a := div_mul_cancel₀ _ hd.ne'
    have hs : t^3 ≤ t^2 := by nlinarith [mul_le_mul_of_nonneg_right hu (sq_nonneg t)]
    have he' := congrArg (fun z : ℝ => z*t) he
    nlinarith [hh t, mul_le_mul_of_nonneg_right (le_abs_self b) (sq_nonneg t),
      mul_le_mul_of_nonneg_right (le_abs_self c) (show 0 ≤ t^3 by positivity),
      mul_le_mul_of_nonneg_left hs (abs_nonneg c),
      mul_pos ha (show 0 < t^2 by positivity)]
  have hp := aux p q r h
  have hn := aux (-p) q (-r) fun t => by nlinarith [h (-t)]
  linarith

open Matrix

theorem chord_unique (u v w : Fin 3 → ℝ)
    (h : u ⨯₃ v = 0) (k : u ⨯₃ w = 0) (hne : v ⨯₃ w ≠ 0) :
    u = 0 := by
  have e := cross_cross_eq_smul_sub_smul u v u
  rw [h, map_zero, LinearMap.zero_apply] at e
  have t := congrArg (fun z => z ⨯₃ w) (sub_eq_zero.mp e.symm)
  simp only [map_smul, LinearMap.smul_apply, k, smul_zero] at t
  have hn := (smul_eq_zero.mp t).resolve_right hne
  exact dotProduct_self_eq_zero.mp hn

end DiscreteGeometry.FanLimit
