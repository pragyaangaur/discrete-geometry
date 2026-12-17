import Mathlib

/-! The six-segment spectral threshold, reparametrization and inversion. -/
namespace DiscreteGeometry.WeightedSix

noncomputable def threshold (x : ℝ) :=
  5+5*x+Real.sqrt (20+24*x+20*x^2)

lemma phase_polynomial (x u : ℝ)
    (h : (5+x)*u^2-(10+10*x)*u+(1+5*x) = 0) :
    ((5+x)*u-(5+5*x))^2 = 20+24*x+20*x^2 := by
  linear_combination (5+x)*h

lemma above_trace {x : ℝ} (hx : 0 ≤ x) : 9+9*x ≤ threshold x := by
  unfold threshold
  have h : 0 ≤ 20+24*x+20*x^2 := by positivity
  nlinarith [Real.sq_sqrt h, Real.sqrt_nonneg (20+24*x+20*x^2),sq_nonneg (x-1)]

lemma reciprocal {x : ℝ} (hx : 0 < x) :
    x * threshold (1/x) = threshold x := by
  unfold threshold
  have h : x * Real.sqrt (20+24*(1/x)+20*(1/x)^2) =
      Real.sqrt (20+24*x+20*x^2) := by
    rw [← Real.sqrt_sq hx.le, ← Real.sqrt_mul (sq_nonneg x)]
    rw [Real.sqrt_sq hx.le]
    congr 1
    field_simp
    ring
  rw [mul_add,h]
  field_simp
  ring

lemma parametrization (z : ℝ) :
    let a := 1-4*z-z^2
    let b := 1+4*z-z^2
    (18-2*z^2-5*a-5*b)^2 = 20*a^2+24*a*b+20*b^2 ∧
      18-2*z^2-5*a-5*b > 0 := by
  dsimp
  constructor
  · ring
  · nlinarith [sq_nonneg z]

lemma scaled_threshold {a b z : ℝ} (ha : 0 < a)
    (ha' : a = 1-4*z-z^2) (hb' : b = 1+4*z-z^2) :
    a * threshold (b/a) = 18-2*z^2 := by
  obtain ⟨h1,h2⟩ := parametrization z
  rw [← ha',← hb'] at h1 h2
  have h3 : 20+24*(b/a)+20*(b/a)^2 = ((18-2*z^2-5*a-5*b)/a)^2 := by
    field_simp
    linarith
  unfold threshold
  rw [h3,Real.sqrt_sq (div_pos h2 ha).le]
  field_simp
  ring

lemma mixed_loss {x : ℝ} (hx : 1 ≤ x) :
    8*x+10 ≤ threshold x ∧ 9*x+9 ≤ threshold x := by
  have h := above_trace (show 0 ≤ x by linarith)
  constructor <;> linarith

lemma subdivision {x : ℝ} (hx : 0 < x) :
    0 < x/(1+x) ∧ x/(1+x) < 1 ∧ 1 < 1+x := by
  exact ⟨by positivity, (div_lt_iff₀ (by positivity : 0 < 1+x)).mpr (by linarith),
    by linarith⟩

end DiscreteGeometry.WeightedSix
