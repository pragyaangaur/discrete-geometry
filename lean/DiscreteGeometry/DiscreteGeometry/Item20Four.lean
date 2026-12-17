import DiscreteGeometry.Item20Seven

/-! Local Pfaffian loss and the strict separation from the heptagonal constant. -/
namespace DiscreteGeometry.Four
open Finset Real

/-- A full four-set has three signed perfect matchings. -/
lemma matching_gap (a b c : ℤ) (ha : a^2 = 1) (hb : b^2 = 1) (hc : c^2 = 1) :
    1 ≤ (a - b + c)^2 := by
  have h (x : ℤ) (hx : x^2 = 1) : x = 1 ∨ x = -1 := by
    have : (x-1)*(x+1) = 0 := by nlinarith
    rw [mul_eq_zero] at this
    omega
  rcases h a ha with rfl|rfl <;> rcases h b hb with rfl|rfl <;>
    rcases h c hc with rfl|rfl <;> norm_num

/-- Two missing pairs may destroy at most eleven four-sets. -/
theorem covered {α : Type*} [DecidableEq α] (A B : Finset α)
    (ha : A.card = 6) (hb : B.card = 6) (h : (A ∩ B).Nonempty) :
    (A ∪ B).card ≤ 11 := by
  have := card_union_add_card_inter A B
  have := card_pos.mpr h
  omega

def countBound (h : ℕ) : ℝ := if h = 0 then 15 else if h = 1 then 9 else if h = 2 then 4 else 0

/-- Squared frequencies x,y,z in the skew normal form. The largest is listed first. -/
lemma slice (h : ℕ) (x y z : ℝ) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (mass : x+y+z = 15-h) (pf : countBound h ≤ x*y+x*z+y*z) :
    1 - 5*(h:ℝ)/14 ≤ y+z := by
  have he : countBound h ≤ (15-(h:ℝ))*(y+z) := by
    rw [← mass]
    nlinarith [mul_nonneg hy hz, sq_nonneg y, sq_nonneg z]
  by_cases hl : h ≤ 2
  · interval_cases h <;> norm_num [countBound] at he ⊢ <;> linarith
  · have hh : (3:ℝ) ≤ h := by exact_mod_cast (show 3 ≤ h by omega)
    linarith

theorem loss (holes : Fin 7 → ℕ) (err : Fin 7 → ℝ) (value : ℝ)
    (total : ∑ i, holes i = 12)
    (localBound : ∀ i, 1 - 5*(holes i : ℝ)/14 ≤ err i)
    (distance : ∑ i, err i = 3*(31-value^2)) :
    value^2 ≤ 632/21 := by
  have h := sum_le_sum (s := univ) (fun i _ => localBound i)
  rw [sum_sub_distrib, ← sum_div, ← mul_sum, ← Nat.cast_sum, total, distance] at h
  norm_num at h
  linarith

lemma root_gap (x : ℝ) (hx : 1 ≤ x)
    (h : 7*x^3 - 35*x^2 + 21*x - 1 = 0) : 301/10 < 7*x := by
  by_contra! hi
  have hq : 0 < 7*x^2 - 49*x/10 - 7/100 := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hi) hq.le]

theorem heptagon_gap : 301/10 < 7 * cot (π/7)^2 := by
  let t := π/7
  have ht : 0 < t := by unfold t; positivity
  have hu : t < π/4 := by unfold t; linarith [pi_pos]
  have hs : 0 < sin t := sin_pos_of_pos_of_lt_pi ht (by linarith [pi_pos])
  have hc : 0 < cos t := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have he := Seven.seven_sine t
  rw [show 7*t = π by unfold t; ring, sin_pi] at he
  have hz := (mul_eq_zero.mp he.symm).resolve_left hs.ne'
  have hle : sin t ≤ cos t := by
    have H := sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ π/4 - t by linarith)
      (by linarith [pi_pos])
    rw [sin_sub, sin_pi_div_four, cos_pi_div_four] at H
    nlinarith [show 0 < Real.sqrt 2 by positivity]
  rw [cot_eq_cos_div_sin]
  apply root_gap
  · have : 1 ≤ cos t / sin t := (one_le_div hs).mpr hle
    nlinarith
  · change 7*((cos t / sin t)^2)^3 - 35*((cos t / sin t)^2)^2 +
        21*(cos t / sin t)^2 - 1 = 0
    field_simp
    linarith

end DiscreteGeometry.Four
