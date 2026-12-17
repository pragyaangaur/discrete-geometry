import Mathlib

/-! The exact sign obstruction used for eight spatial segments. -/
namespace DiscreteGeometry.Eight
open Real

def vol (a b c : Fin 3 → ℝ) : ℝ :=
  Matrix.det (Matrix.of ![a, b, c])

set_option maxHeartbeats 1000000 in
lemma plucker (u a b c d : Fin 3 → ℝ) :
    vol u a b * vol u c d - vol u a c * vol u b d + vol u a d * vol u b c = 0 := by
  simp [vol, Matrix.det_fin_three]
  ring

lemma parity_test (x y z : ℝ) (e : x-y+z = 0) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    ¬ ((x < 0 ↔ z < 0) ∧ ¬ (x < 0 ↔ y < 0)) := by
  rintro ⟨h, k⟩
  rcases lt_or_gt_of_ne hx with a|a
  · have b := h.mp a
    have c : 0 ≤ y := le_of_not_gt (fun hy' => k (iff_of_true a hy'))
    linarith
  · have b : 0 ≤ z := le_of_not_gt (fun hz' => (not_lt_of_ge a.le) (h.mpr hz'))
    have c : y < 0 := by
      by_contra hn
      exact k (iff_of_false (not_lt_of_ge a.le) hn)
    linarith

theorem admissible (u a b c d : Fin 3 → ℝ)
    (hx : vol u a b * vol u c d ≠ 0) (hy : vol u a c * vol u b d ≠ 0)
    (hz : vol u a d * vol u b c ≠ 0) :
    ¬ ((vol u a b * vol u c d < 0 ↔ vol u a d * vol u b c < 0) ∧
      ¬ (vol u a b * vol u c d < 0 ↔ vol u a c * vol u b d < 0)) :=
  parity_test _ _ _ (plucker u a b c d) hx hy hz

theorem octagon_gap : (233:ℝ)/5 < 8 * cot (π/8)^2 := by
  have hs : sin (π/8) ≠ 0 :=
    (sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])).ne'
  rw [cot_eq_cos_div_sin, div_pow, ← mul_div_assoc, lt_div_iff₀ (sq_pos_of_ne_zero hs)]
  have he := cos_two_mul (π/8)
  rw [show 2*(π/8) = π/4 by ring, cos_pi_div_four] at he
  have ht : 1414/1000 < Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  nlinarith [sin_sq_add_cos_sq (π/8)]

theorem integer_bound : 8 * 2^8 * 758^8 < (2:ℕ)^127 := by norm_num

end DiscreteGeometry.Eight
