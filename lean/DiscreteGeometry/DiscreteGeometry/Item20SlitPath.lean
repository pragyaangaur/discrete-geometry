import Mathlib

namespace DiscreteGeometry.SlitPath
set_option autoImplicit false

theorem root_bound (E B C : ℝ) (he : 0 < E) (hc : 0 ≤ C)
    (hb : 25*B ≤ 3*E^2) :
    (6*E/7)^3-E*(6*E/7)^2+B*(6*E/7)-C < 0 := by
  nlinarith [mul_le_mul_of_nonneg_right hb he.le, pow_pos he 3]

theorem norm_test (E R Y B C : ℝ) (he : 0 < E) (hy : 6*E ≤ 7*Y)
    (hc : 0 ≤ C) (hr : 0 ≤ R) (root : Y^3-E*Y^2+B*Y-C=0)
    (h : 7*B ≤ 6*E*R) : E-R ≤ Y := by
  apply le_of_mul_le_mul_left _ (pow_pos (show 0 < Y by linarith) 2)
  have t : B ≤ Y*R := by nlinarith [mul_le_mul_of_nonneg_right hy hr]
  nlinarith only [root,hc,mul_le_mul_of_nonneg_left t (show 0 ≤ Y by linarith)]

theorem signed_link (A D U V E Y : ℝ) (he : 0 < E)
    (hu : 0 ≤ U) (hv : 0 ≤ V) (hd : D=U-V)
    (lo : 6*E ≤ 7*Y) (hi : Y ≤ E)
    (cert : 0 ≤ 6*E*A-7*U+6*V) : D ≤ A*Y := by
  apply le_of_mul_le_mul_left _ he
  rw [hd]
  nlinarith only [mul_nonneg cert (show 0 ≤ Y by linarith),
    mul_le_mul_of_nonneg_right lo hu, mul_le_mul_of_nonneg_right hi hv]

theorem fiber (lo hi bot top : ℝ) (h₁ : lo ≤ bot) (h₂ : top ≤ hi) :
    top-bot ≤ hi-lo := by linarith

theorem collinear_sum {ι X : Type*} [AddCommGroup X] [Module ℝ X]
    (s : Finset ι) (v : ι → X) (a : ι → ℝ) (n : X)
    (h : ∀ i ∈ s, v i = a i • n) :
    ∑ i ∈ s, v i = (∑ i ∈ s, a i) • n := by
  rw [Finset.sum_smul]
  exact Finset.sum_congr rfl h

theorem no_normal_chord {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (x n : X) (a : ℝ) (hn : n ≠ 0) (hx : x ≠ 0)
    (parallel : x = a • n) (plane : inner ℝ x n = 0) : False := by
  rw [parallel,real_inner_smul_left] at plane
  rcases mul_eq_zero.mp plane with h|h
  · rw [h,zero_smul] at parallel
    exact hx parallel
  · exact hn (inner_self_eq_zero.mp h)

def det (x y z : Fin 3 → ℝ) : ℝ :=
  x 0*(y 1*z 2-y 2*z 1)+x 1*(y 2*z 0-y 0*z 2)+x 2*(y 0*z 1-y 1*z 0)

theorem flip (a b c d : Fin 3 → ℝ) :
    det a b c + det a c d - (det a b d + det b c d) =
    -det (b-a) (c-a) (d-a) := by
  simp only [det, Pi.sub_apply]
  ring

theorem translate_three (a b c d u : Fin 3 → ℝ) :
    det (b+u-a) (c+u-a) (d+u-a) - det (b-a) (c-a) (d-a) =
      det u (c-b) (d-b) := by
  simp only [det, Pi.sub_apply, Pi.add_apply]
  ring

end DiscreteGeometry.SlitPath
