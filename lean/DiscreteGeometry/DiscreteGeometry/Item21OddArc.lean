import Mathlib

/-! Quantitative direction stability and the support transition formula. -/
namespace DiscreteGeometry.OddArc
open Real

lemma stability {n t E x y S : ℝ} (hn : 0 < n) (ht : 0 < t)
    (hsize : 64 * n * Real.sqrt n * t ≤ π)
    (hE : n*S ≤ 6*E) (hup : E ≤ 3*n^2*t^2) (hs : x^2+y^2 ≤ S) :
    10*n*|x-y| < π := by
  have h0 : S ≤ 18*n*t^2 := by
    apply le_of_mul_le_mul_left _ hn
    linarith
  have h1 : |x-y|^2 ≤ 36*n*t^2 := by
    rw [sq_abs]
    nlinarith [sq_nonneg (x+y)]
  have hn0 := Real.sqrt_pos.2 hn
  have h2 : |x-y| ≤ 6*Real.sqrt n*t := by
    have h3 : (6*Real.sqrt n*t)^2 = 36*n*t^2 := by
      rw [mul_pow,mul_pow,Real.sq_sqrt hn.le]
      ring
    nlinarith [show 0 < 6*Real.sqrt n*t by positivity]
  linarith [mul_le_mul_of_nonneg_left h2 hn.le,show 0 < n*Real.sqrt n*t by positivity]

lemma tangent_gap {d x : ℝ} (hd : d ∈ Set.Icc (0:ℝ) π)
    (hx : x ∈ Set.Icc (0:ℝ) π)
    (hl : d ≤ x) :
    sin x ≤ sin d + cos d * (x-d) := by
  have h : ∀ y ∈ Set.Icc d x, cos y ≤ cos d := by
    intro y hy
    exact Real.cos_le_cos_of_nonneg_of_le_pi hd.1 (hy.2.trans hx.2) hy.1
  rcases hl.eq_or_lt with he | he
  · simp [he]
  obtain ⟨c,hc,hc'⟩ := exists_hasDerivAt_eq_slope sin cos he
    (continuous_sin.continuousOn) (fun z _ => Real.hasDerivAt_sin z)
  have hz := h c (Set.Ioo_subset_Icc_self hc)
  rw [hc'] at hz
  linarith [(div_le_iff₀ (sub_pos.mpr he)).mp hz]

lemma bridge_diff (r L t a b : ℝ) :
    2*r*cos (t/2)*L*(cos (a+t/2)-cos (a-t/2)) +
      2*b*r^2*sin t*(1-cos t) =
    2*r*sin t*(-L*sin a+b*r*(1-cos t)) := by
  have h : sin t = 2*sin (t/2)*cos (t/2) := by
    have hx := Real.sin_two_mul (t/2)
    rw [show 2*(t/2) = t by ring] at hx
    exact hx
  rw [cos_add,cos_sub,h]
  ring

lemma adjacent (r t x y : ℝ) (hr : 0 < r) (ht : 0 < sin t) :
    0 ≤ 2*r*sin t*(x+y) ↔ -y ≤ x := by
  rw [mul_nonneg_iff_of_pos_left (by positivity : 0 < 2*r*sin t)]
  constructor <;> intro h <;> linarith

lemma correction (r t : ℝ) :
    r^2*sin t - r^2*sin (2*t)/2 = r^2*sin t*(1-cos t) := by
  rw [Real.sin_two_mul]
  ring

lemma monge (a b c d : ℝ) (h : a+d ≤ b+c) (x y : ℝ) :
    a+(b-a)*x+(c-a)*y+(d-b-c+a)*x*y =
      a+(d-c)*x+(c-a)*y+(b+c-a-d)*x*(1-y) ∧ 0 ≤ b+c-a-d := by
  constructor
  · ring
  · linarith

end DiscreteGeometry.OddArc
