import Mathlib

namespace DiscreteGeometry.PhaseSix

theorem secant_argument (m t : ℝ) (hm : 23/4 ≤ m) (hu : m ≤ 11)
    (ht : t^2=m) (hn : 0 ≤ t) :
    7/5 ≤ 10*t/(m+11) := by
  apply (le_div_iff₀ (by linarith : 0 < m+11)).mpr
  have h : 0 ≤ (m-23/4)*(11-m) := mul_nonneg (by linarith) (by linarith)
  have hs : (7/5*(m+11))^2 ≤ (10*t)^2 := by nlinarith
  nlinarith

theorem secant_constant (p : ℝ) (h : 78/100 ≤ p) :
    9/10 < p + (7/5-1)/(1+(7/5)^2) := by norm_num; linarith

theorem phase_slope (t : ℝ) (ht : t^2=23/4) (hn : 0 ≤ t) :
    (5/(27/4)+6/(167/4))/(2*t) < 19/100 := by
  have h : 239/100 < t := by nlinarith
  apply (div_lt_iff₀ (by linarith : 0 < 2*t)).mpr
  norm_num
  linarith

theorem coarse (m r : ℝ) (hr : 36 ≤ r)
    (h : 11 ≤ m ∨ (37/5 ≤ m ∧ 225 ≤ r)) :
    47/4 < 3*r*(m+1)/(3*m+1+2*r) := by
  have hm : 0 < m := by rcases h with h|h <;> linarith
  apply (lt_div_iff₀ (by linarith : 0 < 3*m+1+2*r)).mpr
  rcases h with h|⟨h,h'⟩
  · nlinarith [mul_nonneg (show 0 ≤ m-11 by linarith) (show 0 ≤ r-36 by linarith)]
  · nlinarith [mul_nonneg (show 0 ≤ m-37/5 by linarith) (show 0 ≤ r-225 by linarith)]

theorem envelope (F H Q : ℝ) (hf : 5 ≤ F) (hh : 0 < H) (hu : H ≤ 32)
    (he : 2*H*Q=F) : 1/13 < Q := by
  by_contra! h
  nlinarith [mul_le_mul_of_nonneg_left h hh.le]

theorem increasing (R H Q D : ℝ) (hr : 0 < R) (hh : 4*R ≤ 3*H)
    (hq : 1/13 < Q) (hd : -(1/6) ≤ D) :
    0 < 2*Q+R*((D/2-Q)/H) := by
  have hp : 0 < H := by linarith
  rw [← mul_div_assoc, ← neg_lt_iff_pos_add, ← neg_div, div_lt_iff₀ hp]
  nlinarith [mul_le_mul_of_nonneg_left hh (show 0 ≤ Q by linarith),
    mul_le_mul_of_nonneg_left hd hr.le, mul_lt_mul_of_pos_left hq hr]

theorem denominator (m H Q : ℝ) (hm : 23/4 ≤ m)
    (he : H=11+9/4*(m-23/4)) (hq : 149/50 ≤ Q*H) :
    52 < (m+36)*(1+Q) := by
  have hp : 0 < H := by linarith
  apply (mul_lt_mul_iff_left₀ hp).mp
  have hs := mul_le_mul_of_nonneg_left hq (show 0 ≤ m+36 by linarith)
  rw [he] at *
  nlinarith [sq_nonneg (m-13983/1800)]

theorem threshold (D : ℝ) (hd : 52 ≤ D) :
    47/4 < 36-1260/D := by
  have aux : 1260/D < 36-47/4 := by
    apply (div_lt_iff₀ (by linarith : 0 < D)).mpr
    linarith
  linarith

end DiscreteGeometry.PhaseSix
