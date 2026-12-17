import Mathlib

/-! Equality constraints and exact facet comparison for k = 1 mod 6. -/
namespace DiscreteGeometry.Fan

theorem tight_large (m r j i w : ℝ) (hw : 0 ≤ w) (hj : j ≤ 0) (hr : r ≤ m-3)
    (hi : i-w=m/2-3*j) (ht : i/2-r/4=3/4*(1-j)) :
    j=0 ∧ w=0 ∧ r=m-3 := by
  refine ⟨?_,?_,?_⟩ <;> linarith

theorem tight_pair (s w j g : ℝ) (hw : 0 ≤ w) (hj : j ≤ 0)
    (hint : j=0 ∨ j ≤ -1) (hs : s-w=1-3*j)
    (hg : g=0 ∨ g=1/4) (ht : s/2+g=3/4*(1-j)) :
    j=0 ∧ ((s=1 ∧ w=0 ∧ g=1/4) ∨ (s=3/2 ∧ g=0)) := by
  have he : j=0 := by rcases hint with h|h;exact h;rcases hg with h1|h1 <;> linarith
  refine ⟨he,?_⟩
  rcases hg with h|h
  · right; constructor <;> linarith
  · left; refine ⟨?_,?_,?_⟩ <;> linarith

theorem positive_isolated {x y w : ℝ} (hx : 0 < x)
    (h : 0 < y → w=0) (hw : x ≤ w) (hy : 0 ≤ y) : y = 0 := by
  by_contra! hn
  linarith [h (lt_of_le_of_ne hy (Ne.symm hn))]

theorem four_impossible (a b c : ℝ) (h : a+b+c=2) (hb : b=1)
    (hl : a*b=0) (hr : b*c=0) : False := by
  rw [hb,mul_one] at hl
  rw [hb,one_mul] at hr
  linarith

theorem three_choice (a b : ℝ) (h : a+b=3/2) (hp : a*b=0) :
    (a=3/2 ∧ b=0) ∨ (a=0 ∧ b=3/2) := by
  rcases mul_eq_zero.mp hp with h1|h1
  · right;constructor <;> linarith
  · left;constructor <;> linarith

theorem cramer (a b c d p q x y : ℝ)
    (h1 : a*x+b*y=p) (h2 : c*x+d*y=q) :
    (a*d-b*c)*x=d*p-b*q ∧ (a*d-b*c)*y=a*q-c*p := by
  constructor
  · linear_combination d*h1-b*h2
  · linear_combination a*h2-c*h1

theorem cone_growth (a b c d u v x y : ℝ)
    (ha : a ≤ -2/5) (hc : 2/5 ≤ c) (hb : 0 < b) (hd : 0 < d)
    (hb' : b ≤ 1) (hd' : d ≤ 1)
    (hx : 0 ≤ a*x+b*y) (hy : 0 ≤ c*x+d*y)
    (hu : |u| ≤ 1/40) (hv : 1/5 ≤ v) :
    y/8 ≤ u*x+v*y := by
  have h0 : 0 ≤ y := by
    by_contra! h
    rcases le_total 0 x with h1|h1
    · nlinarith [mul_neg_of_pos_of_neg hb h,mul_le_mul_of_nonneg_right ha h1]
    · nlinarith [mul_neg_of_pos_of_neg hd h,mul_le_mul_of_nonpos_right hc h1]
  have h1 : |x| ≤ 5*y/2 := by
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h]
      nlinarith [mul_le_mul_of_nonneg_right ha h,mul_le_mul_of_nonneg_right hb' h0]
    · rw [abs_of_nonpos h]
      nlinarith [mul_le_mul_of_nonpos_right hc h,mul_le_mul_of_nonneg_right hd' h0]
  have h2 := mul_le_mul hu h1 (abs_nonneg x) (by norm_num)
  rw [← abs_mul] at h2
  linarith [(abs_le.mp h2).1,mul_le_mul_of_nonneg_right hv h0]

theorem fan_gradient (x y D : ℝ) :
    ((x/2+D*y)+(-x/2+D*y))/4 = D*y/2 := by ring

theorem leaves (n l b : ℤ) (_h : 2*(n-1) ≥ l+2*(n-l))
    (h' : 2*(n-1) ≤ l+2*(n-l)+4*b) : l ≤ 2+4*b := by omega

theorem defect_absorption {x y t c e : ℝ} (ht : 0 ≤ t)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (_hc : 0 ≤ c)
    (he : 2*c*t ≤ e) : c*t^2*(x+y) ≤ e*t*(x+y)/2 := by
  have aux := mul_le_mul_of_nonneg_right he (show 0 ≤ t*(x+y) by positivity)
  linarith
end DiscreteGeometry.Fan
