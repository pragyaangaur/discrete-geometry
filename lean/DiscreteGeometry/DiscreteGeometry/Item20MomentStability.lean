import Mathlib

namespace DiscreteGeometry.MomentStability

/-- A gap in the squared volume of the images of a frame. -/
theorem compression (q a p : ℝ) (hq : 0 ≤ q) (hp : q^4 ≤ p + a*(1-p)) :
    (1-a)*(1-p) ≤ 4*(1-q) := by
  nlinarith [mul_nonneg (sq_nonneg (q-1)) (show 0 ≤ q^2+2*q+3 by positivity)]

theorem combine (a b p q : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hb : 0 ≤ b) (hb' : b ≤ 1) (hp' : p ≤ 1)
    (hq : 0 ≤ q) (hq' : q ≤ 1)
    (h : (1-a)*(1-p) ≤ 4*(1-q)) :
    (1-a)*(1-b^2*p) ≤ 6*(1-b*q) := by
  have h1 : (1-a)*(1-b^2) ≤ 2*(1-b) := by
    nlinarith [mul_nonneg ha (show 0 ≤ 1-b^2 by nlinarith)]
  have h2 : (1-a)*(1-b^2*p) ≤ (1-a)*(1-b^2)+(1-a)*(1-p) := by
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr ha')
      (show 0 ≤ 1-b^2 by nlinarith)) (sub_nonneg.mpr hp')]
  nlinarith [mul_le_mul_of_nonneg_right hb' hq,mul_le_mul_of_nonneg_left hq' hb]

theorem stability (g a q p E : ℝ) (hg : 0 < g) (hg' : g ≤ 1)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (h : g*(1-p) ≤ 6*(1-q)) (he : E ≤ 4*(1-a)+4*(1-p)) :
    g*E ≤ 28*(1-a*q) := by
  nlinarith [mul_le_mul_of_nonneg_left he hg.le,
    mul_le_mul_of_nonneg_right hg' (sub_nonneg.mpr ha'),
    mul_le_mul_of_nonneg_right ha' hq,mul_le_mul_of_nonneg_left hq' ha]

theorem nearest {X : Type*} [PseudoMetricSpace X] {ι : Type*}
    (s : Finset ι) (x y : X) (z : ι → X)
    (h : ∀ i ∈ s, dist x y ≤ dist x (z i)) :
    (∏ i ∈ s, dist y (z i)) ≤ 2^s.card * ∏ i ∈ s, dist x (z i) := by
  rw [← Finset.prod_const,← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod₀ (fun _ _ => dist_nonneg)
  intro i hi
  linarith [dist_triangle y x (z i),dist_comm y x,h i hi]

theorem cancel (q f C : ℝ) (hq : 0 < q) :
    C*f*q*(2*C*f/q)=2*C^2*f^2 := by
  field_simp

theorem trade (g E A V J B : ℝ) (hs : J+g*E ≤ B) (ha : 4*A ≤ g*E)
    (hv : V ≤ J+2*A) : V+g*E/2 ≤ B := by
  linarith

end DiscreteGeometry.MomentStability
