import Mathlib

/-! Critical chord and row separation estimates for regular octagon animals. -/
namespace DiscreteGeometry.Packing

lemma root_bounds : 7/5 < Real.sqrt 2 ∧ Real.sqrt 2 < 10/7 := by
  constructor <;> nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num),
    Real.sqrt_nonneg 2]

lemma slack {s d : ℝ} (hs : 1 ≤ s) (hu : s ≤ 11/10)
    (hd : s*d < Real.sqrt 2 - 1/2) :
    s < 2*(Real.sqrt 2 - d) := by
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ s by linarith)
  nlinarith [mul_nonneg (sub_nonneg.mpr hs)
    (show 0 ≤ 2 * Real.sqrt 2 - (s+1) by linarith [root_bounds.1])]

lemma diagonal_chord {s d t : ℝ} (hs : 1 ≤ s) (hu : s ≤ 11/10)
    (hd : s*d < Real.sqrt 2 - 1/2) (ht : 0 ≤ t) (ht' : t < 1) :
    s < (Real.sqrt 2 - d)/(1-t) + (Real.sqrt 2 - d)/(1+t) := by
  have h := slack hs hu hd
  have hm : 0 < 1-t := by linarith
  have hp : 0 < 1+t := by linarith
  field_simp
  nlinarith [mul_nonneg (show 0 ≤ s by linarith) (sq_nonneg t)]

lemma capped_chord {s d t : ℝ} (hs : 1 ≤ s) (hu : s ≤ 11/10)
    (hd : s*d < Real.sqrt 2 - 1/2) (ht : 0 < t) (ht' : t < 1) :
    s < (Real.sqrt 2 - d)/(1-t) + (1-d)/t := by
  have h := slack hs hu hd
  have hm : 0 < 1-t := by linarith
  have hsq := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have ht2 : 0 < t*(1-t) := mul_pos ht hm
  have hn : 0 < Real.sqrt 2 - d - 1/2 := by linarith
  have hz := mul_nonneg hn.le (show 0 ≤ 1-2*t*(1-t) by nlinarith [sq_nonneg (t-1/2)])
  field_simp
  nlinarith [sq_nonneg (t - (1 - Real.sqrt 2/2)), mul_lt_mul_of_pos_right h ht2]

lemma pell_step (a b : ℤ) (h : a^2 - 8*b^2 = 1) :
    (3*a+8*b)^2 - 8*(a+3*b)^2 = 1 := by
  linarith

lemma next_gap (a b : ℝ) :
    (3*a+8*b-2*(a+3*b)*Real.sqrt 2)/2 =
      (3-2*Real.sqrt 2)*((a-2*b*Real.sqrt 2)/2) := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  linear_combination -2*b*h

lemma row_gap {e f x : ℝ} (h : f < e) (hx : 1/2-f ≤ |x|) :
    Real.sqrt 2 < |x| + (Real.sqrt 2 - 1/2 + e) := by
  linarith

/-- A line below the critical height cuts a chord longer than the spacing.
The parameters are horizontal distances to the two ends of the chord. -/
theorem critical_chord {s d t : ℝ} (hs : 1 ≤ s) (hu : s ≤ 11/10)
    (hd : s*d < Real.sqrt 2 - 1/2) (hd0 : 0 ≤ d)
    (ht : 0 ≤ t) (ht' : t ≤ Real.sqrt 2 - 1) :
    let L := min 1 ((Real.sqrt 2 - d)/(1-t))
    let R := if t = 0 then Real.sqrt 2 - d else
      min ((Real.sqrt 2 - d)/(1+t)) ((1-d)/t)
    s < L + R := by
  have ht1 : t < 1 := by linarith [root_bounds.2]
  have hd1 : d < 13/14 := by nlinarith [root_bounds.2]
  have h1 : (1:ℝ)/10 < (Real.sqrt 2 - d)/(1+t) := by
    apply (lt_div_iff₀ (by linarith : 0 < 1+t)).mpr
    linarith [root_bounds.1]
  have h := diagonal_chord hs hu hd ht ht1
  dsimp only
  split
  next he =>
    subst t
    norm_num at h1 h ⊢
    rcases le_total 1 (Real.sqrt 2 - d) with hle | hle
    · rw [min_eq_left hle]
      linarith
    · rw [min_eq_right hle]
      exact h
  next he =>
    have hp : 0 < t := lt_of_le_of_ne ht (Ne.symm he)
    have h2 : (1:ℝ)/10 < (1-d)/t := by
      apply (lt_div_iff₀ hp).mpr
      linarith [root_bounds.2]
    have hc := capped_chord hs hu hd hp ht1
    rw [min_add, add_min, add_min]
    exact lt_min (lt_min (by linarith) (by linarith)) (lt_min h hc)

/-- The area penalty in the finite packing inequality survives adding cells. -/
lemma boundary_term {n area perim length hull : ℝ}
    (hm : length ≤ perim)
    (ho : (Real.sqrt 2 - 1/2)*(n-1-length/2) ≤ area)
    (ha : area + perim/2 + 2*(Real.sqrt 2-1) ≤ hull) :
    (Real.sqrt 2 - 1/2)*(n-1) + 2*(Real.sqrt 2-1) +
      (1-(Real.sqrt 2 - 1/2))*perim/2 ≤ hull := by
  nlinarith [mul_nonneg (show 0 ≤ Real.sqrt 2 - 1/2 by linarith [root_bounds.1])
    (sub_nonneg.mpr hm)]

end DiscreteGeometry.Packing
