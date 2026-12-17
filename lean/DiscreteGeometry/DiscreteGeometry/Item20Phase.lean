import Mathlib

namespace DiscreteGeometry.SixPhase

theorem second_weight (m : ℝ) (he : 29*m^2-210*m+113 = 0)
    (h : 29*m ≥ 105) : 13/2 < m := by
  by_contra! h0
  nlinarith [mul_nonneg (show 0 ≤ 13/2-m by linarith)
    (show 0 ≤ m-1 by linarith)]

theorem derivative_floor (m w B : ℝ) (hm : 9/2 ≤ m) (hw : w^2 ≤ 8)
    (hb : 0 < B) (hs : B^2 ≤ 2) :
    1/2 < 2*m/(B*(m+w^2)) := by
  have hu : B ≤ 10/7 := by nlinarith
  have hp : 0 < m := by linarith
  apply (lt_div_iff₀ (by positivity : 0 < B*(m+w^2))).mpr
  nlinarith [mul_le_mul_of_nonneg_right hu (show 0 ≤ m+w^2 by positivity)]

theorem term_floor (m w : ℝ) (h : 1 ≤ w) (h' : w ≤ m) :
    1 ≤ w*(m+1)/(m+w^2) := by
  have h0 : 0 < m := by linarith
  apply (le_div_iff₀ (by positivity : 0 < m+w^2)).mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h')]

theorem derivative_kernel (x : ℝ) (hx : 1 ≤ x) :
    -(1/8) ≤ (1-x)/(1+x)^2 ∧ (1-x)/(1+x)^2 ≤ 0 := by
  have h : 0 < x := by linarith
  constructor
  · apply (le_div_iff₀ (by positivity : 0 < (1+x)^2)).mpr
    nlinarith [sq_nonneg (x-3)]
  · exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)

theorem envelope_slope (H Q F' : ℝ) (hh : 8 ≤ H) (hq : Q ≤ 2/5)
    (hf : -(1/6) ≤ F') : -(1/16) < (F'/2-Q)/H := by
  apply (lt_div_iff₀ (by linarith : 0 < H)).mpr
  linarith

theorem increasing_R (R Q D E : ℝ) (hr : 3 ≤ R) (hq : 5/26 ≤ Q)
    (hd : -(1/16) ≤ D) (he : 0 ≤ E) (he' : E ≤ 12) :
    0 < 2*R*Q/(1+Q)+E*D := by
  have h : 30/31 ≤ 2*R*Q/(1+Q) := by
    apply (le_div_iff₀ (by linarith : 0 < 1+Q)).mpr
    nlinarith [mul_nonneg (show 0 ≤ R-3 by linarith) (show 0 ≤ Q by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left hd he]

theorem increasing_m (H Q a : ℝ) (hh : 8 ≤ H) (hq : Q ≤ 2/5)
    (ha : 0 ≤ a) (hb : a ≤ 23/5) : 0 < 1-Q*(10+2*a)/H := by
  have h : Q*(10+2*a)/H < 1 := by
    apply (div_lt_iff₀ (by linarith : 0 < H)).mpr
    nlinarith [mul_le_mul_of_nonneg_right hq (show 0 ≤ 10+2*a by linarith)]
  linarith

end DiscreteGeometry.SixPhase
