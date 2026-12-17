import Mathlib

namespace DiscreteGeometry.LinkBudget
set_option autoImplicit false

theorem split_bound (u v a b : ℝ) (h : u^2+v^2=1) :
    (u*a+v*b)^2 ≤ a^2+b^2 := by
  nlinarith [sq_nonneg (u*b-v*a), congrArg (fun t : ℝ => t*(a^2+b^2)) h]

theorem cubic_sign (E B C : ℝ) (he : 0 < E) (hc : 0 ≤ C)
    (hb : 25*B ≤ 3*E^2) :
    (5*E/6)^3-E*(5*E/6)^2+B*(5*E/6)-C < 0 := by
  nlinarith [mul_le_mul_of_nonneg_right hb he.le, pow_pos he 3]

theorem link_loss (a b d Y : ℝ) (ha : a ≤ Y) (hb : 0 ≤ b)
    (hd : 0 ≤ d) (h : d ≤ Y) :
    (a*b+a*d+b*d)*Y-a*b*d ≤ Y^2*(b+d) := by
  have hp : 0 ≤ Y*(b+d)-b*d := by
    nlinarith [mul_nonneg hb (sub_nonneg.mpr h), mul_nonneg (hd.trans h) hd]
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) hp]

theorem signed_transfer (A U V E Y : ℝ) (he : 0 < E) (hu : 0 ≤ U)
    (hv : 0 ≤ V) (lo : 5*E ≤ 6*Y) (hi : Y ≤ E)
    (cert : 0 ≤ 5*E*A-6*U+5*V) : U-V ≤ A*Y := by
  have hy : 0 ≤ Y := by linarith
  apply le_of_mul_le_mul_left _ he
  nlinarith [mul_nonneg cert hy, mul_le_mul_of_nonneg_right lo hu,
    mul_le_mul_of_nonneg_right hi hv]

theorem comparison (E B C Y R P Q z : ℝ) (hy : 0 < Y)
    (hc : 0 ≤ C) (hr : 0 ≤ R)
    (cubic : Y^3-E*Y^2+B*Y-C=0)
    (loss : P*Y-Q ≤ Y^2*z)
    (test : B*R+Q-C ≤ (R*E+P-B)*Y) :
    E-R-z ≤ Y := by
  apply le_of_mul_le_mul_left _ (pow_pos hy 3)
  have iden : Y^3*Y-Y^3*(E-R-z) =
      (Y+R)*(Y^3-E*Y^2+B*Y-C)+C*R+
      Y*((R*E+P-B)*Y-(B*R+Q-C))+Y*(Y^2*z-(P*Y-Q)) := by ring
  rw [cubic] at iden
  linarith only [iden, mul_nonneg hc hr, mul_nonneg hy.le (sub_nonneg.mpr test),
    mul_nonneg hy.le (sub_nonneg.mpr loss)]

theorem midpoint (a b m : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : m^2=a*b) : 2*m ≤ a+b := by
  nlinarith [sq_nonneg (a-b)]

theorem choose_link {ι : Type*} (s : Finset ι) (w f : ι → ℝ)
    (hs : s.Nonempty) (hw : ∀ i ∈ s, 0 < w i)
    (h : 0 ≤ ∑ i ∈ s, w i * f i) : ∃ i ∈ s, 0 ≤ f i := by
  by_contra! hneg
  exact (not_lt.mpr h) (Finset.sum_neg (fun i hi =>
    mul_neg_of_pos_of_neg (hw i hi) (hneg i hi)) hs)

end DiscreteGeometry.LinkBudget
