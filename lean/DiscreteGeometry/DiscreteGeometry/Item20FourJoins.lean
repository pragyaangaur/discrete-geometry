import Mathlib

namespace DiscreteGeometry.FourJoins

theorem numerical : (9:ℝ)/50 < 1/(Real.sqrt 3*Real.pi) := by
  have ht : Real.sqrt 3 < 7/4 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  rw [div_lt_div_iff₀ (by norm_num : (0:ℝ) < 50) (by positivity)]
  nlinarith [Real.pi_lt_d2, Real.pi_pos]

theorem interval_area (l : ℝ) : l*(1-3*l/4) ≤ 1/3 := by
  nlinarith [sq_nonneg (3*l-2)]

theorem residual (l t : ℝ) (hl : 0 < l) : t-t^2/l ≤ l/4 := by
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hl]
  nlinarith [sq_nonneg (2*t-l)]

theorem sign (c g : ℝ) (hc : 9/50 < c)
    (h : 2*c^2*(1-g) ≤ 1/27) : 0 < g := by
  by_contra! hn
  nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg c) hn]

theorem split (a b x y : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : x ≤ 0) (hy : y ≤ 0) (h : a+b=x+y) :
    a=0 ∧ b=0 ∧ x=0 ∧ y=0 := by
  constructor <;> [linarith; constructor <;> [linarith; constructor <;> linarith]]

theorem cap_balance (c d a b e : ℝ)
    (h : c-a-b = d-a+e) : c=d+b+e := by linarith

theorem mean_width (w x y t : ℝ) (h : 2*(x+y) ≤ t)
    (hw : 0 ≤ w) : (w*x+w*y)/2 ≤ w*t/4 := by
  nlinarith [mul_le_mul_of_nonneg_left h hw]

theorem half_product (m z : ℝ) (hz : z^2=m*(1-m)) :
    z ≤ 1/2-(m-1/2)^2 := by
  nlinarith [sq_nonneg (z-1/2)]

theorem envelope (m z : ℝ) (hz : z^2=m*(1-m)) :
    z/2+m^2 * (25/432) ≤ 27/100 := by
  nlinarith [half_product m z hz, sq_nonneg (191*m-108)]

theorem budget (m z T R D : ℝ) (hz : z^2=m*(1-m))
    (ht : 0 ≤ T) (hr : 0 ≤ R) (hb : T+R ≤ 2/3)
    (hd : D ≤ z*T/2+m*Real.sqrt T*Real.sqrt R/4) :
    D ≤ 9/50 := by
  have hy : m*Real.sqrt T*Real.sqrt R/4 ≤
      m^2*T * (25/432) + (27/100)*R := by
    have h := sq_nonneg (25*m*Real.sqrt T-54*Real.sqrt R)
    rw [sub_sq, mul_pow, mul_pow, mul_pow, Real.sq_sqrt ht, Real.sq_sqrt hr] at h
    linarith
  linarith [mul_le_mul_of_nonneg_right (envelope m z hz) ht]

theorem obstruction (m z T R D : ℝ) (hz : z^2=m*(1-m))
    (ht : 0 ≤ T) (hr : 0 ≤ R) (hb : T+R ≤ 2/3)
    (hd : D ≤ z*T/2+m*Real.sqrt T*Real.sqrt R/4)
    (hm : 1/(Real.sqrt 3*Real.pi) ≤ D) : False := by
  linarith [budget m z T R D hz ht hr hb hd, numerical]

end DiscreteGeometry.FourJoins
