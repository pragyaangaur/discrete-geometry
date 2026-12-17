import Mathlib

namespace DiscreteGeometry.FinePressure

theorem reinsert (l W V g : ℝ) (hl : 0 < l) (hm : l < 1)
    (hg : 3*V ≤ (1-l)*g) (hw : V+l*g ≤ W) :
    (1+2*l)*V ≤ (1-l)*W := by
  nlinarith [mul_le_mul_of_nonneg_left hg hl.le,
    mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr hm.le)]

theorem contraction (l W V p : ℝ) (hl : 0 < l)
    (hv : (1+2*l)*V ≤ (1-l)*W) (hp : W-l*p ≤ V) :
    3*W ≤ (1+2*l)*p := by
  apply le_of_mul_le_mul_left _ hl
  nlinarith [mul_le_mul_of_nonneg_left hp (show 0 ≤ 1+2*l by linarith)]

theorem positive (l W p : ℝ) (hl : 0 < l) (hw : 0 < W)
    (hp : 3*W ≤ (1+2*l)*p) : 0 < p := by
  by_contra! h
  nlinarith

theorem upper (W M p t : ℝ) (ht : 0 < t) (ht' : t ≤ 1)
    (h : W+t*p ≤ M*(1+t)^3) (hm : 0 ≤ M) :
    p ≤ 3*M+4*M*t+(M-W)/t := by
  rw [← sub_le_iff_le_add', le_div_iff₀ ht]
  nlinarith [mul_le_mul_of_nonneg_left ht' (show 0 ≤ M*t^2 by positivity)]

theorem uniform (W p l d : ℝ) (hp : 0 < p) (hl : l ≤ d)
    (hb : 3*W ≤ (1+2*l)*p) : 3*W ≤ (1+2*d)*p := by
  nlinarith

theorem variation (a b c x y z : ℝ)
    (h : z=a^2+b^2-2*a*b*c) (hx : x=2-2*c) (hy : y ≤ a*b)
    (hc : c ≤ 1) : y*x ≤ z := by
  nlinarith [mul_le_mul_of_nonneg_right hy (show 0 ≤ x by linarith),
    sq_nonneg (a-b)]

theorem surface (L V k S : ℝ) (hk : 0 < k) (hs : 6*S^2 ≤ 1)
    (hb : k*(L+V) ≤ 6*S) (hn : 0 ≤ L+V) :
    (k*(L+V))^2 ≤ 6 := by
  nlinarith [mul_nonneg hk.le hn]

theorem reference : (9:ℝ)/50 < 1/(Real.sqrt 3*Real.pi) := by
  have ht : Real.sqrt 3 < 7/4 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  rw [div_lt_div_iff₀ (by norm_num : (0:ℝ) < 50) (by positivity)]
  nlinarith [Real.pi_lt_d2, Real.pi_pos]

theorem leaves (L : ℕ) (k V : ℝ) (hk : 9/50 ≤ k) (hv : 0 ≤ V)
    (hb : (k*((L:ℝ)+V))^2 ≤ 6) : L ≤ 13 := by
  by_contra! hn
  have hh : (14:ℝ) ≤ (L:ℝ) := by exact_mod_cast hn
  have h : (9:ℝ)/50*14 ≤ k*((L:ℝ)+V) :=
    mul_le_mul hk (by linarith) (by norm_num) (by linarith)
  nlinarith

end DiscreteGeometry.FinePressure
