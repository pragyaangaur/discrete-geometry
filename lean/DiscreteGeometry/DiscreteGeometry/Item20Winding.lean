import Mathlib

namespace DiscreteGeometry.Winding

-- Coordinates divide the first component by sqrt 3.
theorem support (s t u : ℝ) :
    1+u^2-(s+t)*u-(1-s*t) = (u-s)*(u-t) := by ring

theorem side (s t u : ℝ) (hu : u < s ∨ t < u) (hst : s < t) :
    0 < 1+u^2-(s+t)*u-(1-s*t) := by
  rw [support]
  rcases hu with h | h
  · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
  · exact mul_pos (by linarith) (by linarith)

theorem edge_det (s t : ℝ) :
    (1+s^2)*t-(1+t^2)*s = (t-s)*(1-s*t) := by ring

theorem transition (r : ℝ) :
    (5*(-r/3)-(4-r)*(1-5*r/3)) -
    (3*(-2*r/3)-(2-r)*(1-2*r)) = -2+3*r+r^2/3 := by ring

theorem jump_gap (r : ℝ) (h : 0 ≤ r) (hr : r ≤ 1/4) :
    -2+3*r+r^2/3 ≤ -1 := by nlinarith

theorem cross_minor (H r a b : ℝ) (h : 0 < H) (hr : 0 ≤ r)
    (gap : b-a ≤ -1) : H ≤ a*(H*(1+r))-H*(1+r)*b := by
  have := mul_le_mul_of_nonneg_left gap (show 0 ≤ H*(1+r) by positivity)
  nlinarith [mul_nonneg h.le hr]

def mark (i : ℕ) : ℤ := if i % 3 = 1 then 1 else 0

theorem block (m : ℕ) :
    mark (3*m) + mark (3*m+1) + mark (3*m+2) = 1 := by
  simp [mark, Nat.add_mod]

theorem winding (m : ℕ) :
    ∑ i ∈ Finset.range (3*m), mark i = (m : ℤ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, ih]
    push_cast
    linarith [block m]

theorem open_chain (m : ℕ) :
    (∑ i ∈ Finset.range (3*(m+1)-1), mark i) = (m : ℤ)+1 := by
  have h := winding (m+1)
  rw [Nat.mul_succ, Finset.sum_range_succ] at h
  have hz : mark (3*m+2) = 0 := by simp [mark, Nat.add_mod]
  rw [hz, add_zero] at h
  rw [Nat.mul_succ]
  push_cast at h
  exact h

theorem slope (t u a b d : ℝ) (ht : |t| ≤ 1) (hu : |u| ≤ 1)
    (ha : |a| ≤ 6) (hd : 0 ≤ d) (hb : b-a = d) (h : |u-t| ≤ 2*d) :
    |b*(1+u^2)-a*(1+t^2)| ≤ 26*d := by
  have h1 : |a*(u-t)*(u+t)| ≤ 6*(2*d)*2 := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul ha h (abs_nonneg _) (by norm_num))
      ((abs_add_le u t).trans (by linarith)) (abs_nonneg _) (by positivity)
  have h2 : |d*(1+u^2)| ≤ 2*d := by
    rw [abs_of_nonneg (by positivity : 0 ≤ d*(1+u^2))]
    have := abs_le.mp hu
    nlinarith [mul_le_mul_of_nonneg_left (show 1+u^2 ≤ 2 by nlinarith) hd]
  have he : b*(1+u^2)-a*(1+t^2) = d*(1+u^2)+a*(u-t)*(u+t) := by
    rw [← hb]; ring
  rw [he]
  exact (abs_add_le _ _).trans (by linarith)

theorem weighted (m H L A : ℝ) (hm : 1 ≤ m) (hH : 0 < H)
    (hL : 0 < L) (hl : L ≤ 13*H) (ha : H ≤ A) :
    (m-1)/(169*H) ≤ (m-1)*A/L^2 := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hsq : L^2 ≤ 169*H*H := by nlinarith
  have hh : L^2 ≤ A*(169*H) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hm)]

end DiscreteGeometry.Winding
