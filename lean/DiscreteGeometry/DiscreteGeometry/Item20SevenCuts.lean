import Mathlib
import DiscreteGeometry.Item20RotatedLink

namespace DiscreteGeometry.SevenCuts
set_option autoImplicit false

theorem transfer (A U V E Y : ℝ) (he : 0 < E) (lo : 6*E ≤ 7*Y)
    (hi : Y ≤ E) (hu : 0 ≤ U) (hv : 0 ≤ V)
    (h : 0 ≤ 6*E*A-7*U+6*V) : U-V ≤ A*Y := by
  apply le_of_mul_le_mul_left _ (show 0 < 6*E by linarith)
  nlinarith only [mul_nonneg h (show 0 ≤ Y by linarith),
    mul_le_mul_of_nonneg_right lo hu, mul_le_mul_of_nonneg_right hi hv]

theorem link (a b d Y Z E R B C : ℝ)
    (he : 0 < E) (lo : 6*E ≤ 7*Y) (hi : Y ≤ E)
    (hr : 0 ≤ R) (hc : 0 ≤ C) (hB : 0 ≤ B) (h0 : 0 ≤ a)
    (ha : a ≤ Z) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (split : Z ≤ E-R-b-d)
    (root : Y^3-E*Y^2+B*Y-C=0)
    (cert : 0 ≤ 6*E*(R*E+(a*b+a*d+b*d)-B)-7*(B*R+a*b*d)+6*C) :
    Z ≤ Y := by
  exact RotatedLink.comparison a b d Y Z E R B C (by linarith) (by linarith)
    hr hc ha hb hd split root (transfer _ _ _ _ _ he lo hi (by positivity) hc cert)

theorem bare (Y Z E R B C : ℝ)
    (he : 0 < E) (lo : 6*E ≤ 7*Y) (hi : Y ≤ E)
    (hr : 0 ≤ R) (hc : 0 ≤ C) (hB : 0 ≤ B) (hz : 0 ≤ Z)
    (split : Z ≤ E-R)
    (root : Y^3-E*Y^2+B*Y-C=0)
    (cert : 0 ≤ R*(6*E^2-7*B)-(6*E*B-6*C)) : Z ≤ Y := by
  apply link 0 0 0 Y Z E R B C he lo hi hr hc hB le_rfl hz le_rfl le_rfl
    (by simpa using split) root
  linarith only [cert]

theorem midpoint (u v k : ℝ) (hk : 0 ≤ k) :
    0 ≤ k*(u^2+v^2-2*u*v) := by
  exact mul_nonneg hk (by nlinarith [sq_nonneg (u-v)])

theorem separate (a b x y : ℝ) (hx : x ≤ a) (hy : b ≤ y) (h : 0 < b-a) :
    x < y := by linarith

theorem projector {m n : Type} [Fintype m] [Fintype n] [DecidableEq m]
    (V : Matrix m n ℝ) (W : Matrix n m ℝ) (L : ℝ)
    (cov : V*W = L • (1 : Matrix m m ℝ)) :
    (W*V)*(W*V) = L • (W*V) := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc V W V, cov, Matrix.smul_mul,
    Matrix.one_mul, Matrix.mul_smul]

theorem diagonal {n : Type} [Fintype n] [DecidableEq n]
    (G : Matrix n n ℝ) (L : ℝ) (i : n)
    (proj : G*G = L • G) :
    ∑ j ∈ Finset.univ.erase i, G i j * G j i = G i i * (L-G i i) := by
  have h := congrArg (fun A : Matrix n n ℝ => A i i) proj
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at h
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h
  linarith

theorem upper (s L x : ℝ) (hx : 0 < x) (hs : 0 ≤ s)
    (h : s = x*(L-x)) : x ≤ L := by
  nlinarith

end DiscreteGeometry.SevenCuts
