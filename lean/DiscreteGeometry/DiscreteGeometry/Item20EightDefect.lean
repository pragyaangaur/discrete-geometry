import Mathlib

namespace DiscreteGeometry.EightDefect
set_option autoImplicit false

theorem cubic_bound (E B C : ℝ) (he : 0 < E) (hb : 7*B ≤ E^2) (hc : 0 ≤ C) :
    (9*E/11)^3-E*(9*E/11)^2+B*(9*E/11)-C < 0 := by
  nlinarith only [mul_le_mul_of_nonneg_right hb he.le, pow_pos he 3, hc]

theorem spectral_lower (a x S l : ℝ) (hn : 0 ≤ l) (hs : x^2 ≤ 6*S)
    (hl : 9*(S+2*l) ≤ 2*a^2) :
    0 ≤ a^2 + a*x + (x^2-S)/6-l/3 := by
  nlinarith only [hl, hn, hs, sq_nonneg (6*a+5*x), sq_nonneg a]

theorem spectral_upper (a x S l : ℝ) (hl : 9*(S+2*l) ≤ 2*a^2) :
    a^2 - a*x - (x^2-S)/2+l ≤ 29*a^2/18 := by
  nlinarith only [hl, sq_nonneg (a+x)]

theorem trace_square (t l : ℝ) :
    0 ≤ t^2/2+5*l^2/3+16*t*l/9 := by
  nlinarith only [sq_nonneg (9*t+16*l), sq_nonneg l]

theorem defect (U d b w t l c z r : ℝ) (hu : 0 ≤ U) (hw : 0 ≤ w) (hz : 0 ≤ z)
    (htr : 0 ≤ t/2+5*l/3+16*r/9) (hsq : 0 ≤ z+c/2+2*r)
    (hb : U*(w+4*l+2*c+4*z+4*r) ≤ b)
    (hd : d ≤ U*((w-t)/2+2*l+z+r+29*c/18)) :
    d ≤ 11*b/12 := by
  linarith only [hb, hd, mul_nonneg hu hw, mul_nonneg hu hz,
    mul_nonneg hu htr, mul_nonneg hu hsq]

theorem monotone (D N Y U : ℝ) (hd : 0 ≤ D) (hy : 0 < Y)
    (hn : 2*N ≤ 3*Y) (hu : Y < U) :
    Y*(D-Y*(N-Y)) < U*(D-U*(N-U)) := by
  have h : 0 < D+U^2+U*Y+Y^2-N*(U+Y) := by
    nlinarith only [hd, mul_le_mul_of_nonneg_right hn (show 0 ≤ U+Y by linarith),
      mul_pos (sub_pos.mpr hu) (show 0 < 2*U+Y by linarith)]
  linarith only [mul_pos (sub_pos.mpr hu) h]

theorem reduce (E B C D N Y : ℝ) (hy : 0 < Y) (hc : 0 ≤ C) (hn : N ≤ E)
    (h : Y^3-E*Y^2+B*Y-C = 0) :
    Y*(D+E*(E-N)-B)+C-(E-N)*B ≤ Y*(D-Y*(N-Y)) := by
  have hz : 0 ≤ B-Y*(E-Y) := by
    apply nonneg_of_mul_nonneg_right _ hy
    nlinarith only [h,hc]
  nlinarith only [h, mul_nonneg (sub_nonneg.mpr hn) hz]

theorem certificates (E B Y p q Z : ℝ) (he : 0 < E) (hy : Y ≤ E)
    (hlo : 9*E ≤ 11*Y) (hb : Y*(E-Y) ≤ B) (hp : p ≤ q) (hq : 0 ≤ q)
    (hz : Z < 24*(E-Y)*p) :
    11*Z-48*E*q < 0 ∧ 9*E*Z-264*B*q < 0 := by
  have hh : Z < 24*(E-Y)*q :=
    lt_of_lt_of_le hz (mul_le_mul_of_nonneg_left hp (by linarith))
  have h : 9*E*(E-Y) ≤ 11*B := by
    nlinarith only [hb, mul_le_mul_of_nonneg_right hlo (sub_nonneg.mpr hy)]
  constructor
  · nlinarith only [hh, mul_le_mul_of_nonneg_right hlo hq]
  · nlinarith only [mul_lt_mul_of_pos_left hh he, mul_le_mul_of_nonneg_right h hq]


theorem link_cubic (Y E B C Q V T R : ℝ) (h : Y^3-E*Y^2+B*Y-C=0) :
    (R-Q)*Y*(3*Y^2-2*E*Y+B)+Y*(Q*Y^2-V*Y+T) =
    (R*E-V)*Y^2+(T+(Q-2*R)*B)*Y+(3*R-2*Q)*C := by
  linear_combination (3*R-2*Q)*h

theorem link_lower (Y E A B C P Q M N : ℝ) (hy : 0 < Y) (he : Y ≤ E)
    (hu : 9*E ≤ 11*Y) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (hm : M ≤ 0) (hp : M ≤ P) (hn : 0 ≤ N) (hq : Q ≤ N)
    (h : A*Y^2+P*B*Y+Q*C < 0) :
    81*A*E^2+(81*P+18*M)*B*E+(121*Q-40*N)*C < 0 := by
  have hpos : 0 < E := hy.trans_le he
  have hsq : Y^2 ≤ E^2 := by gcongr
  have hcap : 81*E^2 ≤ 121*Y^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hu (show 0 ≤ 11*Y+9*E by positivity)]
  apply lt_of_mul_lt_mul_right _ (sq_nonneg Y)
  linarith only [mul_lt_mul_of_pos_right h (show 0 < 81*E^2 by positivity),
    mul_nonneg (sub_nonneg.mpr he) (show 0 ≤ (P-M)*B*E*Y by
      exact mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hp) hb) hpos.le) hy.le),
    mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ (-M)*B*E*Y by
      exact mul_nonneg (mul_nonneg (mul_nonneg (neg_nonneg.mpr hm) hb) hpos.le) hy.le),
    mul_nonneg (sub_nonneg.mpr hcap) (mul_nonneg (sub_nonneg.mpr hq) hc),
    mul_nonneg (sub_nonneg.mpr hsq) (mul_nonneg hn hc)]

end DiscreteGeometry.EightDefect
