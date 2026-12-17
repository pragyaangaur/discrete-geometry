import Mathlib

namespace DiscreteGeometry.PhaseFive

theorem secant_argument (m t : ℝ) (hm : 11/2 ≤ m) (hu : m ≤ 10)
    (ht : t^2=m) (hn : 0 ≤ t) :
    27/20 ≤ 9*t/(m+10) := by
  apply (le_div_iff₀ (by linarith : 0 < m+10)).mpr
  have h : 0 ≤ (m-11/2)*(10-m) := mul_nonneg (by linarith) (by linarith)
  have hs : (27/20*(m+10))^2 ≤ (9*t)^2 := by nlinarith
  nlinarith

theorem secant_constant (p : ℝ) (h : 78/100 ≤ p) :
    9/10 < p + (27/20-1)/(1+(27/20)^2) := by norm_num; linarith

theorem phase_slope (t : ℝ) (ht : t^2=11/2) (hn : 0 ≤ t) :
    (5/(13/2)+5/(61/2))/(2*t) < 1/5 := by
  have h : 234/100 < t := by nlinarith
  apply (div_lt_iff₀ (by linarith : 0 < 2*t)).mpr
  norm_num
  linarith

theorem coarse (m r : ℝ) (hm : 11/2 ≤ m) (hr : 25 ≤ r)
    (h : 10 ≤ m ∨ (13/2 ≤ m ∧ 100 ≤ r)) :
    10 < 3*r*(m+1)/(3*m+1+2*r) := by
  apply (lt_div_iff₀ (by linarith : 0 < 3*m+1+2*r)).mpr
  rcases h with h|⟨h,h'⟩
  · nlinarith [mul_nonneg (show 0 ≤ m-10 by linarith) (show 0 ≤ r-25 by linarith)]
  · nlinarith [mul_nonneg (show 0 ≤ m-13/2 by linarith) (show 0 ≤ r-100 by linarith)]

theorem envelope (F H Q : ℝ) (hf : 5 ≤ F) (hh : 0 < H) (hu : H ≤ 24)
    (he : 2*H*Q=F) : 1/12 < Q := by
  by_contra! h
  nlinarith [mul_le_mul_of_nonneg_left h hh.le]

theorem increasing (R H Q D : ℝ) (hr : 0 < R) (hh : R ≤ H)
    (hq : 1/12 < Q) (hd : -(1/6) ≤ D) :
    0 < 2*Q+R*((D/2-Q)/H) := by
  have hp := lt_of_lt_of_le hr hh
  rw [← mul_div_assoc, ← neg_lt_iff_pos_add, ← neg_div, div_lt_iff₀ hp]
  nlinarith [mul_le_mul_of_nonneg_left hh (show 0 ≤ Q by linarith),
    mul_le_mul_of_nonneg_left hd hr.le, mul_lt_mul_of_pos_left hq hr]

theorem denominator (m H Q t : ℝ) (hm : 11/2 ≤ m) (he : H=2*m-1)
    (hq : 3 ≤ Q*H) (ht : t^2=153) :
    27+t ≤ (m+25)*(1+Q) := by
  have hp : 0 < H := by linarith
  apply (mul_le_mul_iff_left₀ hp).mp
  have hs := mul_le_mul_of_nonneg_left hq (show 0 ≤ m+25 by linarith)
  rw [he] at *
  nlinarith [sq_nonneg (2*m-1-t)]

theorem threshold (D t : ℝ) (hd : 27+t ≤ D) (ht : t^2=153) (hp : 0 ≤ t) :
    39/4 < 25-600/D := by
  have h : 1236/100 < t := by nlinarith
  have aux : 600/D < 25-39/4 := by
    apply (div_lt_iff₀ (by linarith : 0 < D)).mpr
    linarith
  linarith

end DiscreteGeometry.PhaseFive
