import Mathlib

namespace DiscreteGeometry.PairMask

theorem square (p j t : ℝ) (hp : 0 < p) :
    -2*j*t ≤ p*t^2+j^2/p := by
  field_simp
  nlinarith [sq_nonneg (p*t+j)]

theorem quartic (p q r j t : ℝ) (hp : 0 < p) (hr : 0 < r)
    (h : j^2/p+j^2/r < q) :
    0 < p-2*j*t+q*t^2-2*j*t^3+r*t^4 := by
  have e : p-2*j*t+q*t^2-2*j*t^3+r*t^4 =
      (p-j*t)^2/p+(q-j^2/p-j^2/r)*t^2+(r*t^2-j*t)^2/r := by
    field_simp
    ring
  rw [e]
  by_cases ht : t=0
  · subst t
    simp
    positivity
  · have hq : 0 < q-j^2/p-j^2/r := by linarith
    positivity

theorem normalize (x y z : ℝ) :
    let t := x+y
    (t^2*(1+z)+z)*(1+x^2)^2-(1+z)*(2*x)*(2*x*(t^2-1)+2*t*(1-x^2)) =
    (1+z)*(t*(1-x^2)-2*x)^2+z*(1+x^2)^2 := by
  dsimp
  ring

theorem reduce (L D B A C m v w u : ℝ)
    (hc : 0 ≤ C) (hb : 0 ≤ B) (hv : 0 < v) (hw : 0 < w) (hu : 0 < u)
    (h : 1 ≤ D*L) (k : A+m < L*B+D*v/(w*u)) :
    A+C+m < (L+v/(w*u*C))*(B+C*D) ∨ C=0 := by
  by_cases he : C=0
  · exact Or.inr he
  left
  have e : v/(w*u*C)*(C*D)=D*v/(w*u) := by
    field_simp
  have h₁ := mul_le_mul_of_nonneg_left h hc
  have h₂ : 0 ≤ v/(w*u*C)*B := by positivity
  linarith

theorem ratio (S A C m g : ℝ) (hs : 0 < S) (ha : 0 < A) (hc : 0 < C)
    (he : S=A+C+m) (hm : 0 < m) (hg : 0 < g)
    (h : g*(A+C) ≤ S) : g*A*C < S^2 ∧ m*A < S^2-g*A*C := by
  have t : 4*(g*A*C) ≤ S^2 := by
    have h₁ := mul_le_mul_of_nonneg_left (show 4*A*C ≤ (A+C)^2 by
        nlinarith [sq_nonneg (A-C)]) (le_of_lt hg)
    have h₂ := mul_le_mul_of_nonneg_right h (show 0 ≤ A+C by positivity)
    nlinarith [show 0 < S*m by positivity, congrArg (fun x => S*x) he]
  have r : 4*(m*A) ≤ S^2 := by
    rw [he]
    nlinarith [sq_nonneg (A-m), show 0 < A*C by positivity, show 0 < m*C by positivity]
  constructor <;> nlinarith [sq_pos_of_pos hs]

theorem scale (a b c d f : ℝ) (hd : 0 ≤ d)
    (h : 1 ≤ f*(1-c)) (he : b^2 ≤ (1-a-f*d)*(1-c)) :
    0 ≤ (1-a)*(1-c)-b^2-d := by
  have u := mul_le_mul_of_nonneg_left h hd
  linarith

theorem determinant (a b c d : ℝ) (hc : 0 < 1-c)
    (h : ∀ t : ℝ, a+2*t*b+t^2*c+d ≤ 1+t^2) :
    b^2 ≤ (1-a-d)*(1-c) := by
  have e := h (b/(1-c))
  field_simp at e
  apply le_of_mul_le_mul_right _ hc
  linarith

theorem lower (x y X Y m p q : ℝ) (hm : 0 ≤ m) (hx : X ≤ x) (hy : Y ≤ y)
    (ha : 0 ≤ p+m*Y) (hb : 0 ≤ q+m*X) :
    p*X+q*Y+m*X*Y ≤ p*x+q*y+m*x*y := by
  have a := mul_nonneg (sub_nonneg.mpr hx) ha
  have b := mul_nonneg (sub_nonneg.mpr hy) hb
  have c := mul_nonneg hm (mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy))
  linarith

end DiscreteGeometry.PairMask
