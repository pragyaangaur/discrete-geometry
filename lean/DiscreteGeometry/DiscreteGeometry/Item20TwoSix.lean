import Mathlib

/-! Two exceptional lengths among six spatial segments. -/
namespace DiscreteGeometry.TwoSix

def bound (x : ℝ) := 4 + 10*x + 4*x^2

lemma phase_factor (x y : ℝ) :
    y^2 - (4+12*x+4*x^2)*y + (4+2*x)*(2*x+4*x^2) =
      (y-bound x)*(y-2*x) := by
  unfold bound
  ring

lemma larger_root {x : ℝ} (hx : 0 < x) : 2*x < bound x := by
  unfold bound
  nlinarith

lemma phase_solution {x z : ℝ}
    (h : (4+2*x)*z^2 - (4+12*x+4*x^2)*z + 2*x+4*x^2 = 0)
    (hu : 2*x < (4+2*x)*z) :
    (4+2*x)*z = bound x := by
  have he : ((4+2*x)*z - bound x)*((4+2*x)*z-2*x) = 0 := by
    rw [← phase_factor]
    linear_combination (4+2*x)*h
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (sub_pos.mpr hu).ne')

lemma reciprocal {x : ℝ} (hx : 0 < x) :
    x^2 * bound (1/x) = bound x := by
  unfold bound
  field_simp
  ring

lemma critical_equation (a b x : ℝ) :
    x*(a+2*b*x)*(10+8*x)-3*a*bound x =
      4*(b*x^2*(4*x+5)-a*(x^2+5*x+3)) := by
  unfold bound
  ring

lemma increasing {x y : ℝ} (hx : 0 < x) (hy : x < y) :
    x^2*(4*x+5)/(x^2+5*x+3) < y^2*(4*y+5)/(y^2+5*y+3) := by
  have hp := hx.trans hy
  apply (div_lt_div_iff₀ (by positivity : 0 < x^2+5*x+3)
    (by positivity : 0 < y^2+5*y+3)).mpr
  have h : 0 < (y-x)*(4*x^2*y^2+20*x*y*(x+y)+12*(x^2+x*y+y^2)+25*x*y+15*(x+y)) :=
    mul_pos (sub_pos.mpr hy) (by positivity)
  linarith

lemma digit_bound : (2:ℤ)*720*100^6 < 2^64 := by norm_num

lemma incompatible {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 0) :
    |a+b| ≤ max |a| |b| := by
  rw [abs_of_nonneg ha, abs_of_nonpos hb]
  exact abs_le.mpr ⟨by linarith [le_max_right a (-b)], by linarith [le_max_left a (-b)]⟩

end DiscreteGeometry.TwoSix
