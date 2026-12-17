import Mathlib

namespace DiscreteGeometry.TwoScale

theorem reverse_order (s t x y : ℝ) (hs : 0 < s) (ht : t < 0)
    (ha : s*x < s*y) (hb : t*x < t*(y-s)) :
    x < y ∧ y-s < x := by
  constructor
  · exact lt_of_mul_lt_mul_left ha hs.le
  · by_contra! h
    linarith [mul_le_mul_of_nonpos_left h ht.le]

theorem radial_block (a b c : ℝ) (h : 0 < a) (h' : a ≤ b) (hb : 0 < b)
    (hc : a*c ≤ 0) : 0 ≤ a/b ∧ a/b ≤ 1 ∧ c ≤ 0 := by
  exact ⟨by positivity, (div_le_one hb).mpr h',
    le_of_mul_le_mul_left (by simpa using hc) h⟩

theorem grid (n C m : ℕ) (hm : m ≤ n) :
    m*(C*n) + (n-m)*(C*n) = C*n^2 := by
  rw [← Nat.add_mul, Nat.add_sub_of_le hm]
  ring

theorem count_bound (n C m : ℕ) (hm : m ≤ n) :
    m + (n-m)*(C*n) ≤ n+C*n^2 := by
  have h := Nat.mul_le_mul_right (C*n) (Nat.sub_le n m)
  nlinarith

theorem interval_error (l d v : ℝ) (hd : d ≤ l)
    (h : l-d ≤ l*v) : |l-d| ≤ l*v := by
  rw [abs_of_nonneg (sub_nonneg.mpr hd)]
  exact h

theorem rescale (x y r e : ℝ) (hy : 0 ≤ y) (hr : 0 < r)
    (h : y ≤ r) (hx : x ≤ (1-y/r)^3*e) (he : e ≤ 0) :
    x ≤ (1-3*y/r)*e := by
  have hz : 0 ≤ y/r := by positivity
  have hv : y/r ≤ 1 := (div_le_one hr).mpr h
  have ha : 1-3*(y/r) ≤ (1-y/r)^3 := by
    nlinarith [mul_nonneg (sq_nonneg (y/r)) (show 0 ≤ 3-y/r by linarith)]
  have hb := mul_le_mul_of_nonpos_right ha he
  rw [← mul_div_assoc] at hb
  exact hx.trans hb

theorem cubes (n ρ m : ℝ) (hn : 0 < n) (hm : ρ*n/2 ≤ m) :
    ρ/(2*n^2) ≤ m*(1/n)^3 := by
  field_simp
  linarith

theorem margin (B L C ρ n W S : ℝ) (hn : 0 < n) (hc : 0 < C)
    (h : 12*L < C*B*ρ) (hw : B-L/(C*n^2) ≤ W)
    (hs : S ≤ B-B*ρ/(12*n^2)) :
    S + (C*B*ρ-12*L)/(12*C*n^2) ≤ W ∧ S < W := by
  have hu : S + (C*B*ρ-12*L)/(12*C*n^2) ≤ W := by
    calc
      _ ≤ B-B*ρ/(12*n^2) + (C*B*ρ-12*L)/(12*C*n^2) := by gcongr
      _ = B-L/(C*n^2) := by field_simp; ring
      _ ≤ W := hw
  have hp : 0 < (C*B*ρ-12*L)/(12*C*n^2) := div_pos (sub_pos.mpr h) (by positivity)
  exact ⟨hu, by linarith⟩

end DiscreteGeometry.TwoScale
