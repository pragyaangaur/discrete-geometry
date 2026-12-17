import Mathlib

namespace DiscreteGeometry.Ends

theorem bend (a h r : ℝ)
    (he : r^2 = a^2+h^2) : 2*a*(r-a) ≤ h^2 := by
  nlinarith [sq_nonneg (r-a)]

theorem trim (h d : ℝ) (hh : 0 < h) (hd : 0 ≤ d) (h0 : d ≤ h) :
    1/2 ≤ h/(h+d) := by
  rw [le_div_iff₀ (by positivity : 0 < h+d)]
  linarith

theorem gain (a y h r : ℝ) (ha : 0 < a) (hy : 0 < y)
    (hh : 0 < h) (hr : 1/2 ≤ r) :
    a*y*h/4 ≤ 2*a*y*h*r^3 := by
  have he := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hr 3
  nlinarith [mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ a*y*h)]

theorem scaling (x : ℝ) (hx : 0 ≤ x) (hu : x ≤ 1) :
    (1+x)^3 ≤ 1+7*x := by
  nlinarith [mul_nonneg hx (show 0 ≤ 1-x^2 by nlinarith)]

theorem obstruction (M a y h : ℝ) (ha : 0 < a) (hh : 0 < h)
    (hs : M+a*y*h/4 ≤ M*(1+7*h^2/a)) : a^2*y ≤ 28*M*h := by
  field_simp at hs
  apply le_of_mul_le_mul_right _ hh
  linarith

theorem reattach (M s x : ℝ) (hm : 0 < M) (hl : M+3*M*x ≤ s)
    (hu : s ≤ M) : x ≤ 0 := by
  by_contra! h
  nlinarith

theorem secant (p q x t : ℝ) (ht : 0 < t) (h : x ≤ p)
    (he : q = p+t) : x < q := by linarith

theorem leaves (a b e : ℕ) (h : a+3*b+2*e=2*(a+b+e-1))
    (ha : 2 ≤ a) (hu : a ≤ 4) : a=b+2 ∧ b ≤ 2 := by omega

theorem atom (a D : ℝ) (hd : D^2=3/4) (hp : 0 < D) (ha : a ≤ 1-D) :
    a < 27/200 := by nlinarith

theorem pieces (n : ℕ) (h : 1 ≤ (n : ℝ)*(27/200)) : 8 ≤ n := by
  by_contra! hn
  have h0 : (n : ℝ) ≤ 7 := by exact_mod_cast (show n ≤ 7 by omega)
  linarith

theorem eight (D : ℝ) (hd : D^2=3/4) (hp : 0 < D)
    (h : D*(1+9/588) ≤ 7/8) : False := by nlinarith

theorem tangent_estimate (x y : ℝ) (hx : 0 < x) (h : x+x^3/3 ≤ y)
    (hr : 3/14 ≤ x) : x*(1+9/588) ≤ y := by
  have h0 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3/14) hr 2
  nlinarith [mul_le_mul_of_nonneg_left h0 hx.le]

end DiscreteGeometry.Ends
