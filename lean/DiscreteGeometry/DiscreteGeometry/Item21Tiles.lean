import Mathlib

namespace DiscreteGeometry.Tiles
open Real

theorem kink (u : ℝ) :
    sin (3*u) + sin u - 2*cos (2*u)*sin u = 2*sin u := by
  have h := sin_sub (2*u) u
  rw [show 2*u-u=u by ring] at h
  rw [show 3*u = 2*u+u by ring, sin_add]
  linarith

theorem smooth (a t : ℝ) :
    sin (a+t)+sin (a-t)-2*cos t*sin a = 0 := by
  rw [sin_add, sin_sub]; ring

theorem gain (D C s r : ℝ) (hd : D ≤ 2+r) (hc : 1 ≤ C)
    (hs : r ≤ s) : D ≤ s+2*C := by linarith

theorem lower (n t c z h : ℝ) (hn : 4100 ≤ n) (ht : t ≤ 0.00307)
    (hc : 0.999 ≤ c) (hz : 0.634*n-3.15-24*n*t-2.01 ≤ z)
    (hh : h=2*c*z) : 1.1*n ≤ h := by
  have hh1 : 0.557*n ≤ z := by nlinarith [mul_le_mul_of_nonneg_left ht (show 0 ≤ n by linarith)]
  nlinarith [mul_le_mul_of_nonneg_right hc (show 0 ≤ z by linarith)]

theorem curvature (n t u s c a b : ℝ) (ht : 0 < t) (hn : 12.56 ≤ n*t)
    (hu : 1.1*n ≤ u) (hs : s ≤ t) (hc : 0.99*t^2 ≤ 2*(1-c))
    (he : a+b-2*c*u ≤ 4*s) : a+b-2*u < -9*t := by
  have h0 : 0 < n := pos_of_mul_pos_left (by linarith : 0 < n*t) ht.le
  have h1 := mul_le_mul_of_nonneg_right hc (show 0 ≤ u by linarith)
  have h2 := mul_le_mul_of_nonneg_right hu (sq_nonneg t)
  have h3 := mul_le_mul_of_nonneg_right hn ht.le
  linarith

theorem no_gap (f : ℕ → ℝ) (l r : ℕ) (t : ℝ) (ht : 0 < t)
    (hl : l+1 < r) (ha : f (l+1)-f l ≤ 4*t)
    (hb : f (r-1)-f r ≤ 4*t)
    (hh : ∀ i, l < i → i < r → f (i-1)+f (i+1)-2*f i < -9*t) : False := by
  have aux : ∀ i, l+1 ≤ i → i < r → f (i+1)-f i < -4*t := by
    intro i
    induction i with
    | zero => omega
    | succ i ih =>
      intro h1 h2
      have he := hh (i+1) (by omega) h2
      rw [Nat.add_sub_cancel] at he
      rcases eq_or_lt_of_le (show l ≤ i by omega) with h|h
      · subst i; linarith
      · linarith [ih (by omega) (by omega)]
  have h := aux (r-1) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at h
  linarith

theorem widths (a b k : ℤ) (h : b+1-a < k+2) : b-a ≤ k := by omega

theorem tail (m : ℕ) (h : 4*((m:ℤ)-1) ≤ m-1+192) : m ≤ 65 := by omega

theorem prefix_coeff (a t : ℝ) :
    2*sin a-sin (a+t)-sin (a-t) = 2*(1-cos t)*sin a := by
  rw [sin_add, sin_sub]; ring

end DiscreteGeometry.Tiles
