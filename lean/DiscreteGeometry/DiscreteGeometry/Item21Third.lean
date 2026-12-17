import Mathlib

/-! Projection and area charges for odd multiples of three. -/
namespace DiscreteGeometry.OddThird

theorem wedge_bound {u a h d e : ℝ} (hd : 0 < d) (_he : 0 ≤ e)
    (hp : d*h ≤ d*u+e*a) (hm : d*h ≤ d*u-e*a) :
    h ≤ u ∧ d*h + e*|a| ≤ d*u := by
  constructor
  · exact le_of_mul_le_mul_left (by linarith) hd
  · rcases le_total 0 a with h|h
    · rw [abs_of_nonneg h];linarith
    · rw [abs_of_nonpos h];linarith

theorem transverse {a v r h E : ℝ} (_hr : 0 ≤ r) (hl : r ≤ h/2)
    (hb : 0 ≤ a) (hu : a ≤ h+E) (he : 0 ≤ E)
    (hv : v = a-r/2) : |v| ≤ h+E-r/2 := by
  rw [abs_le]
  constructor <;> linarith

theorem transfer {r h E x v : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1)
    (he : 0 ≤ E) (hv : v ≤ h+E-r/2)
    (hr : h/2 + 3*x*h/4 ≤ r+x*v) :
    h/2-2*x*E ≤ r := by
  have h1 : (1-x/2)*(h/2-r) ≤ x*E := by
    nlinarith [mul_le_mul_of_nonneg_left hv hx]
  by_contra! h2
  have h3 : 0 ≤ h/2-r := by nlinarith [mul_nonneg hx he]
  nlinarith [mul_nonneg (sub_nonneg.mpr hu) h3]

theorem same_colour_slack (h x : ℝ) :
    (h/2+3*x*h/4)/2 - h/4 = 3*x*h/8 := by ring

theorem area_identity (a b c d : ℝ) :
    (1+a)*(1+d)-b*c = 1+(a+d)+(a*d-b*c) := by ring

theorem trace_identity (a b c d D : ℝ) (hd : D^2=3/4) :
    a+((a/2+b*D)/2+D*(c/2+d*D))+
      ((a/2-b*D)/2-D*(c/2-d*D))=3*(a+d)/2 := by
  linear_combination 2*d*hd

theorem sector_identity (x y theta : ℝ) :
    (2*(x+y)+4*theta/3)/8 - theta/6 = (x+y)/4 := by ring

theorem edge_budget {f w n b u : ℝ} (hf : 3*n-9*b ≤ f)
    (hw : n-4-21*b+u ≤ w) :
    3/2*(n-2-12*b)+3*u/4 ≤ (f+3*w)/4 := by linarith

theorem absorb {x y u b t : ℝ} (_ht : 0 ≤ t) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hu : 0 ≤ u) (hb : 0 ≤ b) (hl : t ≤ 1/4) :
    t*(x+y+u+b) ≤ (x+y+u+b)/4 := by
  nlinarith [mul_le_mul_of_nonneg_right hl (show 0 ≤ x+y+u+b by positivity)]

theorem angle_expansion (t D : ℝ) :
    (1+2*D*t)*(t^2-2*D*t^3) = t^2-4*D^2*t^4 := by ring

theorem order_three {z : ℂ} (hz : z^3 = 1) (hn : z ≠ 1) :
    1+z+z^2=0 := by
  apply (mul_eq_zero.mp (show (z-1)*(1+z+z^2)=0 by linear_combination hz)).resolve_left
  exact sub_ne_zero.mpr hn

theorem two_relations (a b : ℤ) :
    (a+2*b)+(2*a+b)=3*(a+b) := by ring

theorem vertical_balance {x y : ℤ} (h : 3 ∣ x+y) :
    ∃ a b : ℤ, x=a+2*b ∧ y=2*a+b := by
  obtain ⟨c,hc⟩ := h
  exact ⟨y-c,x-c,by omega,by omega⟩

open Finset

theorem finite_difference (z w : ℂ) (n : ℕ) :
    (∑ j ∈ range (n+1), w * (z^j * (-1:ℂ)^(n-j) * (n.choose j : ℂ))) =
       w * (z-1)^n := by
  rw [← mul_sum, sub_eq_add_neg, add_pow]

theorem coefficient_balance (n : ℕ) (hn : 0 < n) :
    (∑ j ∈ range (n+1), (-1:ℂ)^(n-j) * (n.choose j : ℂ)) = 0 := by
  simpa [zero_pow hn.ne'] using finite_difference 1 1 n

theorem row_height {c s h D : ℝ}
    (he : h*(c/2+D*s)=1-c) :
    c+(c/2+D*s)*h=1 := by linarith

theorem outside_strip {p d b x u v : ℝ} (hd : 0 < d) (hb : 0 ≤ b)
    (hu : d*b ≤ u) (hv : 0 ≤ v) (hx : p/2 ≤ v+x*b) (hx0 : 0 ≤ x) :
    d*p/2 ≤ (d+x)*(u+v) := by
  nlinarith [mul_le_mul_of_nonneg_left hx hd.le, mul_le_mul_of_nonneg_left hu hx0,
    mul_nonneg hd.le (show 0 ≤ u by linarith [mul_nonneg hd.le hb]), mul_nonneg hx0 hv]

end DiscreteGeometry.OddThird
