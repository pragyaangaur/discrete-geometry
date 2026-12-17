import Mathlib
import DiscreteGeometry.Item20LinkBudget

namespace DiscreteGeometry.RotatedLink
set_option autoImplicit false

theorem corrected_loss (a b d Y Z : ℝ)
    (hy : 0 < Y) (hz : Y < Z) (ha : a ≤ Z)
    (hb : 0 ≤ b) (hd : 0 ≤ d) (hs : b+d < Y) :
    (a*b+a*d+b*d)*Y-a*b*d < Y^2*(b+d+(Z-Y)) := by
  have ht : 0 ≤ Y*(b+d)-b*d := by
    nlinarith [mul_nonneg hb (show 0 ≤ Y-d by linarith),mul_nonneg hy.le hd]
  have hu : Y*(b+d)-b*d < Y^2 := by
    nlinarith [mul_nonneg hb hd,mul_lt_mul_of_pos_left hs hy]
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) ht,
    mul_pos (sub_pos.mpr hz) (sub_pos.mpr hu)]

theorem comparison (a b d Y Z E R B C : ℝ)
    (hy : 0 < Y) (lo : 5*E ≤ 6*Y)
    (hr : 0 ≤ R) (hc : 0 ≤ C)
    (ha : a ≤ Z) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (split : Z ≤ E-R-b-d)
    (root : Y^3-E*Y^2+B*Y-C=0)
    (cert : B*R+a*b*d-C ≤ (R*E+(a*b+a*d+b*d)-B)*Y) :
    Z ≤ Y := by
  by_contra! hz
  have loss := corrected_loss a b d Y Z hy hz ha hb hd (by linarith)
  have h : Y^3*Y-Y^3*(E-R-(b+d+(Z-Y))) =
      (Y+R)*(Y^3-E*Y^2+B*Y-C)+C*R+
      Y*((R*E+(a*b+a*d+b*d)-B)*Y-(B*R+a*b*d-C))+
      Y*(Y^2*(b+d+(Z-Y))-((a*b+a*d+b*d)*Y-a*b*d)) := by ring
  rw [root] at h
  have hm := mul_le_mul_of_nonneg_left (show Y ≤ E-R-(b+d+(Z-Y)) by linarith) (pow_pos hy 3).le
  linarith only [h, hm, mul_nonneg hc hr, mul_nonneg hy.le (sub_nonneg.mpr cert),
    mul_pos hy (sub_pos.mpr loss)]

theorem signed_comparison (a b d Y Z E R B C M U V : ℝ)
    (he : 0 < E) (lo : 5*E ≤ 6*Y) (hi : Y ≤ E)
    (hr : 0 ≤ R) (hc : 0 ≤ C) (hm : 0 < M)
    (hu : 0 ≤ U) (hv : 0 ≤ V)
    (ha : a ≤ Z) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (split : Z ≤ E-R-b-d)
    (root : Y^3-E*Y^2+B*Y-C=0)
    (parts : U-V = M^3*(B*R+a*b*d-C))
    (cert : 0 ≤ 5*E*(M^3*(R*E+(a*b+a*d+b*d)-B))-6*U+5*V) :
    Z ≤ Y := by
  apply comparison a b d Y Z E R B C (by linarith) lo hr hc ha hb hd split root
  have h := LinkBudget.signed_transfer _ U V E Y he hu hv lo hi cert
  rw [parts, mul_assoc (M^3) _ Y] at h
  exact le_of_mul_le_mul_left h (pow_pos hm 3)

end DiscreteGeometry.RotatedLink
