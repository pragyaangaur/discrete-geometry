import Mathlib

/-! Quantitative estimates for a tree projection and the determinant functional. -/
namespace DiscreteGeometry.StrictVolume

lemma pair_projection (x y : ℝ) (a b : Bool)
    (h : a = true → b = true → 0 ≤ x*y) :
    (if a then |x| else 0) + (if b then |y| else 0) ≤
      (|x|+|y|+|x+y|)/2 := by
  cases a <;> cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true]
  · linarith [abs_nonneg x, abs_nonneg y, abs_nonneg (x+y)]
  · linarith [abs_add_le (x+y) (-x), abs_neg x,
      show |x+y + -x| = |y| by ring_nf]
  · linarith [abs_add_le (x+y) (-y), abs_neg y,
      show |x+y + -y| = |x| by ring_nf]
  · have hp := h rfl rfl
    rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
    · rw [abs_of_nonneg hx, abs_of_nonneg hy, abs_of_nonneg (add_nonneg hx hy)]
      linarith
    · have he : x = 0 ∨ y = 0 := by
        by_contra! hh
        exact (mul_neg_of_pos_of_neg (lt_of_le_of_ne hx hh.1.symm)
          (lt_of_le_of_ne hy hh.2)).not_ge hp
      rcases he with rfl | rfl <;> simp
    · have he : x = 0 ∨ y = 0 := by
        by_contra! hh
        exact (mul_neg_of_neg_of_pos (lt_of_le_of_ne hx hh.1)
          (lt_of_le_of_ne hy hh.2.symm)).not_ge hp
      rcases he with rfl | rfl <;> simp
    · rw [abs_of_nonpos hx, abs_of_nonpos hy, abs_of_nonpos (add_nonpos hx hy)]
      linarith

lemma vector_saving {z t : ℝ} (ht : 2*t^2=1+z) :
    (1-z^2)/16 ≤ (1-t)/2 := by
  nlinarith [sq_nonneg (1-z), sq_nonneg (1-t)]

lemma moment_lower {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    1-(m:ℝ)*(1-x) ≤ x^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Nat.cast_succ]
    have h := mul_le_mul_of_nonneg_right ih hx
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (sq_nonneg (1-x))]

lemma moment_window {m : ℝ} (hl : 1600 ≤ m) (hr : m ≤ 2400) :
    1/6400 + 1/(2*m+1) ≤ (1/1600)*(1-m/6400) := by
  have h : 0 < 2*m+1 := by linarith
  rw [← le_sub_iff_add_le', div_le_iff₀ h]
  nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr)]

lemma binomial_induction {m b : ℝ} (hm : 1 ≤ m) (hb : 1 ≤ 4*m*b^2) :
    1 ≤ 4*(m+1)*(b*(2*m+1)/(2*m+2))^2 := by
  have hp : 0 < 2*m+2 := by linarith
  rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity : 0 < (2*m+2)^2)]
  nlinarith only [mul_le_mul_of_nonneg_right hb (sq_nonneg (2*m+2)),
    mul_nonneg (show 0 ≤ 4*(m+1) by linarith) (sq_nonneg b)]

lemma coefficient_floor {m b : ℝ} (hm : 1600 ≤ m) (hu : m ≤ 2400)
    (hb : 0 ≤ b) (hw : 1 ≤ 4*m*b^2) :
    1/524288 ≤ b/(2*m-1) := by
  have h : 1/100 ≤ b := by
    nlinarith [mul_le_mul_of_nonneg_right hu (sq_nonneg b)]
  rw [le_div_iff₀ (by linarith : 0 < 2*m-1)]
  linarith

lemma energy_gap :
    (2:ℝ)/100000000000 < 800*(1/524288)*(1/6400)^2 := by norm_num

lemma width_cap {x w : ℝ} (hx : (x-1/3)^2 ≤ 4/100000000000)
    (hw : w^2 ≤ x) : w ≤ 59/100 := by
  have : x ≤ 34/100 := by nlinarith
  nlinarith

lemma cubic_saving {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1/1600) :
    299/100*x ≤ 1-(1-x)^3 := by
  nlinarith [mul_nonneg hx (sq_nonneg x)]

lemma final_margin {t : ℝ} (ht : 1/80 ≤ t) :
    1/100000000000 + (9/4*(59/100)*(1/1600)^2+(1/1600)^3)*t <
        (39/100)*(299/100)*(1/1600)*t^2/16 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ t by linarith)]

lemma strict_bound {B T q : ℝ} (hl : 1/80 ≤ q) (hu : q ≤ 1) (ht : 39/100 ≤ T)
    (h : B ≤ T*(1-(1/1600)*q^2/16)^3 +
      (9/4*(59/100)*(1/1600)^2+(1/1600)^3)*q) :
    B < T-1/100000000000 := by
  have hq : 0 ≤ q := by linarith
  have hs := cubic_saving (x := (1/1600)*q^2/16) (by positivity) (by nlinarith)
  have h1 := mul_le_mul_of_nonneg_left hs (show 0 ≤ T by linarith)
  have h2 := mul_le_mul_of_nonneg_right ht (show 0 ≤ 299/100*((1/1600)*q^2/16) by positivity)
  linarith only [h,h1,h2,final_margin hl]

end DiscreteGeometry.StrictVolume
