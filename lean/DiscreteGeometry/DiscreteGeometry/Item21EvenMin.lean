import Mathlib

/-! Chord and area bounds for even regular polygons. -/
namespace DiscreteGeometry.EvenMin
open Real

noncomputable def ordinate (a x : ℝ) := (1 - x*cos a)/sin a
noncomputable def chord (a b x : ℝ) := (1-x)*ordinate a x + x*ordinate b (1-x)
noncomputable def score (u v : ℝ) := cos u/(2*sin u) + sin u/(cos v+cos u)

lemma product_sines (u v : ℝ) :
    sin (u+v)*sin (u-v) = (cos v - cos u)*(cos v + cos u) := by
  rw [sin_add, sin_sub]
  linear_combination cos v ^ 2 * sin_sq_add_cos_sq u - cos u ^ 2 * sin_sq_add_cos_sq v

lemma chord_square (u v x : ℝ) (ha : 0 < sin (u+v)) (hb : 0 < sin (u-v))
    (hs : 0 < sin u) (hp : 0 < cos v + cos u) :
    2*sin u*(sin (u+v)*sin (u-v))*(chord (u+v) (u-v) x - score u v) =
      cos u*(sin u*(2*x-1)+sin v)^2 := by
  have hh : sin (u+v)*sin (u-v) * chord (u+v) (u-v) x =
      (1-x)*sin (u-v)+x*sin (u+v)-x*(1-x)*sin (2*u) := by
    unfold chord ordinate
    rw [show 2*u = (u+v)+(u-v) by ring, sin_add (u+v) (u-v)]
    field_simp
    ring
  have he : 2*sin u*(sin (u+v)*sin (u-v))*score u v =
      cos u*(sin u^2 - sin v^2) + 2*sin u^2*(cos v-cos u) := by
    have h : sin u^2 - sin v^2 = (cos v-cos u)*(cos v+cos u) := by
      nlinarith [sin_sq_add_cos_sq u, sin_sq_add_cos_sq v]
    unfold score
    rw [product_sines, h]
    field_simp
  rw [mul_sub, he, mul_assoc (2*sin u), hh, sin_add, sin_sub, sin_two_mul]
  ring

lemma chord_bound (u v x : ℝ) (ha : 0 < sin (u+v)) (hb : 0 < sin (u-v))
    (hs : 0 < sin u) (hc : 0 ≤ cos u) (hp : 0 < cos v + cos u) :
    score u v ≤ chord (u+v) (u-v) x := by
  have h := chord_square u v x ha hb hs hp
  have hn : 0 ≤ cos u*(sin u*(2*x-1)+sin v)^2 := by positivity
  apply sub_nonneg.mp
  exact nonneg_of_mul_nonneg_right (h.symm ▸ hn : 0 ≤ 2*sin u*(sin (u+v)*sin (u-v))*
    (chord (u+v) (u-v) x-score u v)) (by positivity)

lemma score_mono (u v w : ℝ) (hs : 0 ≤ sin u)
    (hp : 0 < cos w + cos u) (h : cos w ≤ cos v) : score u v ≤ score u w := by
  exact add_le_add_right (div_le_div_of_nonneg_left hs hp (by linarith)) _

lemma central (u : ℝ) (hs : 0 < sin u) (hc : 0 < 1+cos u) :
    score u 0 = ordinate u (1/2) := by
  unfold score ordinate
  rw [cos_zero]
  field_simp
  nlinarith [sin_sq_add_cos_sq u]

lemma adjacent (u v : ℝ) (hs : 0 < sin u) (hc : 0 < cos u)
    (h : cos v = -cos (3*u)) :
    score u v = ordinate (π-2*u) (1/2) := by
  have he : cos v + cos u = 4*cos u*sin u^2 := by
    rw [h, cos_three_mul]
    linear_combination -4*cos u * sin_sq_add_cos_sq u
  unfold score ordinate
  rw [he, sin_pi_sub, cos_pi_sub, sin_two_mul, cos_two_mul]
  field_simp
  nlinarith [sin_sq_add_cos_sq u]

lemma clearance {D θ h x : ℝ}
    (hd : D*sin θ + cos θ/2 = 1)
    (hx : (1/2-x)*cos θ < (h-D)*sin θ) : 1 < x*cos θ + h*sin θ := by
  linarith

lemma area {n d p A V H : ℝ} (hd : 0 < d)
    (ho : n ≤ V/d + p/2 + 1) (hm : V+p/2+A ≤ H) :
    d*(n-1)+A+(1-d)*p/2 ≤ H := by
  have h := (le_div_iff₀ hd).mp (show n-p/2-1 ≤ V/d by linarith)
  linarith

lemma comparison (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    (1+3*y^2)/(4*y) - (1+3*x^2)/(4*x) =
      (y-x)*(3*x*y-1)/(4*x*y) := by
  field_simp
  ring

lemma half_angle (u : ℝ) (hs : 0 < sin u) (hc : 0 < cos u) :
    ordinate (2*u) (1/2) = (1+3*tan u^2)/(4*tan u) := by
  unfold ordinate
  rw [tan_eq_sin_div_cos, sin_two_mul, cos_two_mul]
  field_simp
  nlinarith [sin_sq_add_cos_sq u]

lemma balance (d : ℕ) (w R L : ℝ) (hl : 0 < L) :
    w^d*(R*L)^d*(w*R/L^d) = (w*R)^(d+1) := by
  rw [mul_pow R, pow_succ, mul_pow w]
  field_simp

lemma diameter_cost {w R L : ℝ} (hr : 2 ≤ R) (hl : 0 ≤ L) :
    w+R*L/2 ≤ w+(R-1)*L := by
  nlinarith

end DiscreteGeometry.EvenMin
