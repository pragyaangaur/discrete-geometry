import Mathlib

/-! Edge coalescence and the three-arm bound in the polygon maximum problem. -/
namespace DiscreteGeometry.Dido

/-- Both endpoint variations are forced to be extremal. -/
lemma coalesce {a b p q r M : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : (a+b)*r ≤ a*p + b*q) (hp : p ≤ M) (hq : q ≤ M) :
    r ≤ M ∧ (r = M → p = M ∧ q = M) := by
  constructor
  · apply le_of_mul_le_mul_left _ (add_pos ha hb)
    nlinarith
  · intro he
    subst r
    constructor <;> nlinarith

/-- A determinant term of two pairs of opposite increments vanishes in
nonalternating cyclic order. -/
lemma cancellation (a b c d : ℝ) :
    (a*d-b*c) + (a*(-d)-b*(-c)) + ((-a)*d-(-b)*c) +
      ((-a)*(-d)-(-b)*(-c)) = 0 := by ring

lemma tripod_pair {x y z r : ℝ} (hr : r^2 = 3) (h : x^2+y^2=z^2)
    (hz : 0 ≤ z) : r*y ≤ 2*z+x := by
  have hx : -z ≤ x := by nlinarith [sq_nonneg y]
  have he : (2*z+x)^2-(r*y)^2 = (z+2*x)^2 := by
    linear_combination -y^2*hr - 3*h
  nlinarith [sq_nonneg (z+2*x)]

lemma perimeter_sq (x y z : ℝ) : (x+y+z)^2 ≤ 3*(x^2+y^2+z^2) := by
  nlinarith [sq_nonneg (x-y),sq_nonneg (x-z),sq_nonneg (y-z)]

lemma triangle_three {p A R r : ℝ} (hr : 0 < r)
    (h : p^2+6*r*A ≤ 54) :
    A+R*p ≤ 9/r+3*r*R^2/2 := by
  apply le_of_mul_le_mul_left _ (show 0 < 6*r by positivity)
  have hc := sq_nonneg (p-3*r*R)
  have hd : 6*r*(9/r) = 54 := by field_simp; ring
  linarith

lemma triangle_large {p A R r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hR : 0 ≤ R) (hb : 3*R ≤ s) (he : r^2 = 3)
    (ha : 2*r*A ≤ s^2) (h : p^2+6*r*A ≤ 6*s^2) :
    A+R*p ≤ s^2/(2*r)+r*s*R := by
  have hd : (r*s)^2 = 3*s^2 := by rw [mul_pow,he]
  have hc : 3*A+s*p ≤ 3*(s^2/(2*r))+s*(r*s) := by
    apply le_of_mul_le_mul_left _ hr
    have ht : r*(s^2/(2*r)) = s^2/2 := by field_simp
    nlinarith [sq_nonneg (p-r*s)]
  have hA : A ≤ s^2/(2*r) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  apply le_of_mul_le_mul_left _ hs
  linarith [mul_le_mul_of_nonneg_left hc hR, mul_le_mul_of_nonneg_left hA
    (sub_nonneg.mpr hb)]

end DiscreteGeometry.Dido
