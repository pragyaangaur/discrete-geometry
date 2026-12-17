import Mathlib

namespace DiscreteGeometry.Nine

theorem majorant (y : ℝ) :
    y ≤ 1 - (35/72)*(1-y^2) - (125/648)*(1-y^2)^2 + (125/648)*(y-1)*(y-4/5)^2*(y+13/5) := by
  apply le_of_eq
  ring

theorem upper (y t : ℝ) (hy : 0 ≤ y) (hm : y ≤ 1) (ht : t = 1-y^2) :
    y ≤ 1 - (35/72)*t - (125/648)*t^2 := by
  rw [ht]
  have h : 0 ≤ (1-y)*(y-4/5)^2*(y+13/5) := by
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hm) (sq_nonneg _)) (by linarith)
  nlinarith [majorant y]

theorem diag : (1:ℝ) - 35/72 - 125/648 = 26/81 := by norm_num

theorem fourth {ι : Type*} [Fintype ι] (x a : ι → ℝ)
    (hc : ∑ i, x i * a i = 1/5) (ha : ∑ i, (a i)^2 = 1/5) :
    1/5 ≤ ∑ i, (x i)^2 := by
  have h : 0 ≤ ∑ i, ((x i)^2 - 2*(x i * a i) + (a i)^2) := by
    apply Finset.sum_nonneg
    intro i _
    nlinarith [sq_nonneg (x i - a i)]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hc, ha] at h
  linarith

theorem contraction (a b c : ℝ) (h : a^2+b^2+c^2=1) :
    (3*(a^4+b^4+c^4)+6*(a^2*b^2+a^2*c^2+b^2*c^2))/15 = 1/5 := by
  nlinarith [congrArg (fun x : ℝ => x^2) h]

theorem average (s d q : ℝ) (hd : 1/9 ≤ d) (hq : 1/5 ≤ q)
    (h : s ≤ 1 - (35/72)*(1/3) - (125/648)*q - (26/81)*d) :
    s ≤ 2227/2916 := by linarith

theorem tangent (x y : ℝ) (hx : 3/16 ≤ x) (ht : x+x^3/3 ≤ y) :
    (1+3/256)*x ≤ y := by
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3/16) hx 2
  nlinarith [mul_le_mul_of_nonneg_right h (show 0 ≤ x by linarith)]

theorem contradiction (s d : ℝ) (hd : d^2=3) (hp : 0 < d)
    (hs : 0 ≤ s) (hu : s ≤ 2227/2916) (hl : 1+3/256 ≤ d*s^2) : False := by
  have h : d ≤ 1733/1000 := by nlinarith
  have h2 : s^2 ≤ (2227/2916:ℝ)^2 := by nlinarith
  nlinarith [mul_le_mul h h2 (sq_nonneg _) (by norm_num : (0:ℝ) ≤ 1733/1000)]


theorem width (x y z : ℝ) (h : x+y+z=0) (hx : x ≤ y) (hz : y ≤ z) :
    |x|+|y|+|z|-(z-x) = min |x| (min |y| |z|) := by
  rw [abs_of_nonpos (show x ≤ 0 by linarith), abs_of_nonneg (show 0 ≤ z by linarith)]
  rcases le_total y 0 with hy | hy
  · rw [abs_of_nonpos hy, min_eq_left (by linarith : -y ≤ z),
        min_eq_right (by linarith : -y ≤ -x)]
    ring
  · rw [abs_of_nonneg hy, min_eq_left hz, min_eq_right (by linarith : y ≤ -x)]
    ring

theorem weighted_width (x y z a b c r : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (ha : r ≤ a) (hb : r ≤ b) (hc : r ≤ c) (hr : 0 ≤ r) :
    r * min x (min y z) ≤ min (a*x) (min (b*y) (c*z)) := by
  rw [mul_min_of_nonneg _ _ hr, mul_min_of_nonneg _ _ hr]
  exact min_le_min (mul_le_mul_of_nonneg_right ha hx)
    (min_le_min (mul_le_mul_of_nonneg_right hb hy) (mul_le_mul_of_nonneg_right hc hz))

theorem deficit (p d : ℝ) (hp : 0 < p) (hu : p ≤ 22/7)
    (h : (173/100:ℝ) ≤ d) :
    3/200 ≤ d / p * (1 - (47/48)/(1+3/400)) := by
  have hq : (173/100)/(22/7) ≤ d/p := by
    rw [div_le_div_iff₀ (by norm_num) hp]
    linarith
  linarith

theorem baseline (s : ℝ) (hs : 0 < s) (hu : s ≤ 1733/1000) :
    (763/1000:ℝ)^2 ≤ (1+1/108)/s := by
  rw [le_div_iff₀ hs]
  linarith

theorem conversion (x e : ℝ) (hx : 0 ≤ x) (hs : x^2 ≤ 2/3)
    (he : 0 ≤ e) (hh : (763/1000:ℝ)^2+3*e ≤ x^2) :
    763/1000+37/20*e ≤ x := by
  have h1 : x ≤ 817/1000 := by nlinarith
  have h2 : 763/1000 ≤ x := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]

theorem masses (x y r d : ℝ) (hx : x ≤ r) (hy : y ≤ r)
    (hr : r < 1/10) (hd : x^2+y^2+(1-x-y)^2/8 ≤ d) :
    1/10 + 5/2*(1/10-r)^2 ≤ d := by
  nlinarith [sq_nonneg (x-y), mul_nonneg (show 0 ≤ 2*r-x-y by linarith)
      (show 0 ≤ 2/5-2*r-x-y by linarith)]

theorem junction_mean (r s e : ℝ) (hr : 0 ≤ r) (he : 2*r*(3/200) ≤ e)
    (hs : 763/1000+37/20*e ≤ s) : 763/1000+11/200*r ≤ s := by linarith

theorem ten (s d r : ℝ) (hl : 763/1000+11/200*r ≤ s)
    (hd : 1/10 ≤ d) (hv : r < 1/10 → 1/10+5/2*(1/10-r)^2 ≤ d)
    (hu : s ≤ 1 - (35/72)*(1/3) - (125/648)*(1/5) - (26/81)*d) : False := by
  by_cases h : r < 1/10
  · nlinarith [hv h, sq_nonneg (r-1709/26000)]
  · linarith

end DiscreteGeometry.Nine
