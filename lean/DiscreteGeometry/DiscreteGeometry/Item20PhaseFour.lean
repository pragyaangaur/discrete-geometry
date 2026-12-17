import Mathlib

namespace DiscreteGeometry.PhaseFour

theorem secant_argument (m t : ℝ) (hm : 5 ≤ m) (hu : m ≤ 10)
    (ht : t^2=m) (hn : 0 ≤ t) :
    21/20 ≤ 11*t/(2*m+13) := by
  apply (le_div_iff₀ (by linarith : 0 < 2*m+13)).mpr
  have h : 0 ≤ (m-5)*(10-m) := mul_nonneg (by linarith) (by linarith)
  have hs : (21/20*(2*m+13))^2 ≤ (11*t)^2 := by nlinarith
  nlinarith

theorem secant_constant (p : ℝ) (h : 78/100 ≤ p) :
    23/160 ≤ (p + (21/20-1)/3)/(13/2-1) := by norm_num; linarith

theorem phase_excess (m a s : ℝ)
    (h : 23/160*s ≤ 23/100*(m-a)) : s ≤ 8/5*(m-a) := by linarith

theorem phase_slope (t : ℝ) (h : 223/100 ≤ t) :
    (5/6+4/21)/(2*t) ≤ 23/100 := by
  apply (div_le_iff₀ (by linarith : 0 < 2*t)).mpr
  linarith

theorem ratio_envelope (f h Q : ℝ) (hf : 5 ≤ f) (hf' : f ≤ 63/10)
    (hh : 9 ≤ h) (hh' : h ≤ 20) (he : 2*h*Q=f) :
    1/8 ≤ Q ∧ Q ≤ 7/20 := by
  constructor
  · by_contra! he'
    nlinarith [mul_lt_mul_of_pos_left he' (show 0 < 2*h by linarith)]
  · by_contra! he'
    nlinarith [mul_lt_mul_of_pos_left he' (show 0 < 2*h by linarith)]

theorem R_slope (R H Q F' : ℝ) (hR : 0 < R) (hH : R ≤ H)
    (hQ : 1/8 ≤ Q) (hF : -(1/6) ≤ F') :
    0 < 2*Q + R*((F'/2-Q)/H) := by
  have hp : 0 < H := lt_of_lt_of_le hR hH
  rw [← mul_div_assoc, ← neg_lt_iff_pos_add, ← neg_div, div_lt_iff₀ hp]
  nlinarith [mul_le_mul_of_nonneg_left hH (show 0 ≤ Q by linarith),
    mul_le_mul_of_nonneg_left hF hR.le]

theorem m_slope (a H Q : ℝ) (ha : 5 ≤ a) (hb : a ≤ 51/10) (hh : 9 ≤ H)
    (hq : Q ≤ 7/20) : 0 < 1-Q*(8/5*(a+16)-9)/H := by
  have he : Q*(8/5*(a+16)-9)/H < 1 := by
    apply (div_lt_iff₀ (by linarith : 0 < H)).mpr
    nlinarith [mul_le_mul_of_nonneg_right hq (show 0 ≤ 8/5*(a+16)-9 by linarith)]
  linarith

end DiscreteGeometry.PhaseFour
