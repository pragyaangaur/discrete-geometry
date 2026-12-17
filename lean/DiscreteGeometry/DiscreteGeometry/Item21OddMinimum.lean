import Mathlib

/-! Discrete and metric estimates for odd regular polygon packings. -/
namespace DiscreteGeometry.OddMinimum

/-- Even positions are A, odd positions are B. The base angles in sixths
of pi are -1, -3 and 1. The offsets are in units of pi/k. -/
def spine : List (ℤ × ℤ) :=
  [(-1,0),(-1,1),(-1,0),(-3,8),(-1,0),(-1,1),(-1,0),(-1,-1),
   (-1,0),(-3,-8),(-1,0),(-1,-1),(-1,0),
   (1,0),(1,1),(1,0),(1,1),(1,0),(1,1),(1,0),(1,1),(1,0),
   (1,-1),(1,0),(1,-1),(1,0),(1,-1),(1,0),(1,-1),(1,0)]

theorem spine_grid :
    spine.length = 30 ∧
    spine.zipIdx.all (fun z => decide (((z.1.1 + 1) / 2 + z.1.2 - (z.2 : ℤ)) % 2 = 0)) = true := by
  decide

theorem spine_counts :
    [spine.count (-1,0), spine.count (-1,1), spine.count (-1,-1),
     spine.count (1,0), spine.count (1,1), spine.count (1,-1),
     spine.count (-3,8), spine.count (-3,-8)] = [7,2,2,9,4,4,1,1] := by
  decide

theorem grid_gap (k a b : ℤ) (hk : k % 2 = 1) (ht : k % 3 ≠ 0)
    (hb : 1 ≤ b) (hb' : b ≤ 5) : 1 ≤ |6*a - b*k| := by
  have h : 6*a ≠ b*k := by
    interval_cases b <;> omega
  rcases le_total 0 (6*a-b*k) with hh|hh
  · rw [abs_of_nonneg hh]; omega
  · rw [abs_of_nonpos hh]; omega

theorem vertex_count (n m : ℝ) (degree : 2*(n-1) ≤ (n-m)+6*m) :
    n-2 ≤ 5*m := by linarith

theorem cap_defect (a T q c : ℝ) (ha : 0 ≤ a) (ht : a ≤ T) (hc : 0 < c)
    (h : c*a*(T-a) ≤ q) :
    c*T*min a (T-a) ≤ 2*q := by
  rcases le_total a (T-a) with he|he
  · rw [min_eq_left he]
    nlinarith [mul_nonneg (mul_nonneg hc.le ha) (sub_nonneg.mpr he)]
  · rw [min_eq_right he]
    nlinarith [mul_nonneg (mul_nonneg hc.le (sub_nonneg.mpr ht)) (sub_nonneg.mpr he)]

theorem stagger (x y c s r E : ℝ) (hx : |x| ≤ E) (hy : 1+10*E ≤ y)
    (hc : 0 ≤ c) (hu : c ≤ 1) (hs : |s-1/2| ≤ E)
    (he : 0 < E) (hr : r ≤ 1+E) (hr' : 0 ≤ r) (hcircle : c^2+s^2=1) :
    r^2 < (c+x)^2 + (y-s)^2 := by
  obtain ⟨hl,hh⟩ := abs_le.mp hx
  obtain ⟨_,hs'⟩ := abs_le.mp hs
  have hcx : -E ≤ c*x := by nlinarith
  have hrs : r^2 ≤ (1+E)^2 := by nlinarith
  have hys' : y*(y-2*s) ≥ 8*E+80*E^2 := by
    nlinarith [mul_nonneg (show 0 ≤ y-1-10*E by linarith) (show 0 ≤ y-2*s by linarith),
      mul_nonneg (show 0 ≤ y-2*s-8*E by linarith) he.le]
  nlinarith [sq_nonneg x]

theorem blend (H n D p q u v : ℝ) (hu : 0 < u) (hv : 0 < v)
    (h₁ : D*n+u*p ≤ H) (h₂ : D*n+q-v*p ≤ H) :
    D*n+u*q/(u+v) ≤ H := by
  rw [← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h₁ hv.le, mul_le_mul_of_nonneg_left h₂ hu.le]

end DiscreteGeometry.OddMinimum
