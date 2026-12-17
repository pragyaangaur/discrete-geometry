import Mathlib

namespace DiscreteGeometry.Trace

theorem support (m x : ℝ) (h : ∀ t : ℝ, t*m ≤ t^2*x) : m=0 := by
  by_contra hm
  let t := m/(|x|+1)
  have ht : t*(|x|+1)=m := div_mul_cancel₀ _ (by positivity)
  have hn : t ≠ 0 := div_ne_zero hm (by positivity)
  nlinarith [h t, mul_le_mul_of_nonneg_left (le_abs_self x) (sq_nonneg t),
    congrArg (fun y : ℝ => t*y) ht, sq_pos_of_ne_zero hn]

theorem radial_derivative (f g a b : ℝ) (hf : 0 < f) (hb : g = a*f+b) :
    g/f-a = b/f := by rw [hb, add_div, mul_div_cancel_right₀ _ hf.ne']; ring

theorem norm_error (r p x y : ℝ) (hp : 1/2 ≤ p) (h : 0 ≤ r)
    (hx : |x| ≤ r) (hy : |y| ≤ r) :
    |x/p+y/p^2| ≤ 6*r := by
  have hp' : 0 < p := by linarith
  have h1 : |x/p| ≤ 2*r := by
    rw [abs_div, abs_of_pos hp', div_le_iff₀ hp']
    nlinarith
  have h2 : |y/p^2| ≤ 4*r := by
    rw [abs_div, abs_of_pos (by positivity : 0 < p^2), div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left (show 1/4 ≤ p^2 by nlinarith) h]
  exact (abs_add_le _ _).trans (by linarith)

theorem convexity_gap (m d r : ℝ) (hm : 0 < m) (hd : d^2 ≤ r/m) :
    m*d^2 ≤ r := by
  rw [le_div_iff₀ hm] at hd
  linarith

theorem perturbation (m M h d : ℝ) (hm : 0 < m)
    (h0 : m*d^2 ≤ M*h*d) (hd : 0 < d) : d ≤ (M/m)*h := by
  rw [div_mul_eq_mul_div, le_div_iff₀ hm]
  apply le_of_mul_le_mul_right _ hd
  linarith

theorem strict_side (t q e : ℝ) (h : 0 < q) (he : |e| ≤ q/4*t^2)
    (ht : t ≤ -1 ∨ 2 ≤ t) : 0 < q*t*(t-1)+e := by
  have ha : t^2 ≤ 2*t*(t-1) := by rcases ht with h1|h1 <;> nlinarith
  have hb : 0 < t^2 := by rcases ht with h1|h1 <;> nlinarith
  nlinarith [(abs_le.mp he).1,mul_pos h hb,mul_le_mul_of_nonneg_left ha h.le]

theorem equal_endpoints (a b : ℝ) (f : ℝ → ℝ)
    (hs : ∀ x, f x = (x-a)*(x-b)) : f a=f b := by simp [hs]

theorem projected (a b c : ℝ) (h : |a-b| ≤ c) : a ≤ b+c := by
  linarith [(abs_le.mp h).2]

theorem contradiction_gap (B m p : ℝ) (hb : 0 < B)
    (h : 9*p*m ≤ B*(47/24)/2) (hm : B ≤ 9*p*m) : False := by linarith

end DiscreteGeometry.Trace
