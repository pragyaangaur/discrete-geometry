import Mathlib
namespace DiscreteGeometry.LinearRange

theorem repetitions (n t r E : ℝ) (hn : 0 < n) (ht : 0 < t) (hb : n*t ≤ 1/20)
    (ha : 3*r ≤ 4*n*E) (he : E ≤ 3*n^2*t^2) : r ≤ n/100 := by
  have h : E ≤ 3/400 := by nlinarith [mul_pos hn ht]
  nlinarith [mul_le_mul_of_nonneg_left h hn.le]

theorem off_star (n d : ℝ) (hn : 6 ≤ n) (hd : d ≥ n-1-n/100)
    (h : 1+(2*n-1)/4-0.28-0.008 ≤ n-1-d+3) : False := by linarith

theorem spread (n t a : ℝ) (hn : 0 < n) (ht : 0 ≤ t) (hb : n*t ≤ 1/20)
    :
    n^2*(|a|/n+t)^2 ≤ (11/10)*a^2+11/400 := by
  have he : n^2*(|a|/n+t)^2 = (|a|+n*t)^2 := by
    rw [← mul_pow, mul_add, mul_div_cancel₀ _ hn.ne']
  rw [he, ← sq_abs a]
  have h0 := mul_nonneg hn.le ht
  have h1 := sq_nonneg (|a|-10*n*t)
  nlinarith

theorem ramp (m : ℝ) (hm : 2 ≤ m) :
    0.75*m*(m^2-1)/6 - (1.1*m*(m^2-1)/12 + 0.0275*m)/2 ≥ 0.39 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hm) (sq_nonneg m),
    mul_nonneg (sub_nonneg.mpr hm) (show 0 ≤ m+2 by linarith)]

theorem hidden (n t v h : ℝ) (hn : 3 ≤ n) (ht : 0 < t)
    (hb : n*t ≤ 1/20) (hu : v+0.39/n ≤ h)
    (hl : h ≤ v+(1.02*n+1.6)*t^2) : False := by
  have hn' : 0 < n := by linarith
  have hh : 0.39/n ≤ (1.02*n+1.6)*t^2 := by linarith
  rw [div_le_iff₀ hn'] at hh
  have h1 := mul_le_mul_of_nonneg_right (show 1.02*n+1.6 ≤ 1.56*n by linarith)
    (sq_nonneg t)
  nlinarith [mul_le_mul_of_nonneg_right h1 hn'.le, mul_pos hn' ht]

theorem gap (n S D : ℝ) (hs : 0.57*n ≤ S)
    (hd : 2*S ≤ 3*D) : 0.38*n ≤ D := by linarith

theorem spectral (n t D E a : ℝ) (hn : 0 < n) (hd : 0.38*n ≤ D)
    (ha : 0 ≤ a) (hu : D*a ≤ 4*E)
    (he : E ≤ 1.52*n^2*t^2) : a ≤ 16*n*t^2 := by
  apply le_of_mul_le_mul_left _ (show 0 < 0.38*n by positivity)
  nlinarith [mul_le_mul_of_nonneg_right hd ha]

theorem force (n t r : ℝ) (hb : n*t ≤ 1/20) (hn3 : 3 ≤ n)
    (hr : 0.57*n-4*n*t ≤ r) : 0.5*n ≤ r := by linarith

theorem angular (n r t d : ℝ) (hn : 0 < n) (hr : 0.5*n ≤ r)
    (ht : 0 < t) (hu : r*d ≤ 2.06*n*t^2) : d < 4.2*t^2 := by
  by_contra! h
  nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ r by linarith),
    mul_le_mul_of_nonneg_right hr (sq_nonneg t), mul_pos hn (sq_pos_of_pos ht)]

theorem few (n r : ℕ) (hn : n < 100) (hr : 100*r ≤ n) : r = 0 := by omega

theorem distance_loss (x y a : ℝ) (h : x-y=a) :
    a^2 ≤ 2*(x^2+y^2) := by subst a; nlinarith [sq_nonneg (x+y)]

theorem distance_sum (m : ℕ) :
    6*(∑ i ∈ Finset.range m, ∑ j ∈ Finset.range i, ((i:ℝ)-j)) =
      (m:ℝ)*(m^2-1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    have hh : 2*(∑ j ∈ Finset.range m, (j:ℝ)) = (m:ℝ)*(m-1) := by
      clear ih
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, mul_add, ih]
        push_cast
        ring
    push_cast
    linear_combination -3*hh

end DiscreteGeometry.LinearRange
