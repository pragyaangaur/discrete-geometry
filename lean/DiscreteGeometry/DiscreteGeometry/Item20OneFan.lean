import Mathlib

namespace DiscreteGeometry.OneFan

theorem angular (h c C t d r : ℝ) (hh : 0 < h) (hc : c=h*C)
    (ha : h=c*t+d*c/r) : 1-C*t = d*C/r := by
  apply mul_left_cancel₀ hh.ne'
  rw [hc] at ha
  linear_combination ha

theorem energy (E h s C N g r t d : ℝ) (hC : 0 < C)
    (hs : s=h*(N+C)) (hg : g=1-C*t) (hd : d*C=g*r)
    (he : s*h=d*r+(E-h^2*N+t*r^2)/2) :
    E+h^2*C+(1+g)*r^2/C=3*s*h := by
  field_simp
  linear_combination -2*r*hd - r^2*hg - 2*C*he - C*h*hs

theorem value (h s S : ℝ) (hs : s=h*S) :
    S*(s*h)^3=(s^2*h)^2 := by rw [hs]; ring

theorem extra (C c h x r g : ℝ) (hC : 0 < C) (hc : c=h*C)
    (hx : x^2=c^2+r^2) : x^2/C+g*r^2/C=h^2*C+(1+g)*r^2/C := by
  rw [hx,hc]
  field_simp
  ring

theorem pair (U C g t : ℝ) (hc : 0 < C) (hg : g=1-C*t) :
    (U-g)/C=t+(U-1)/C := by
  rw [hg]
  field_simp
  ring

theorem mass (a b c s : ℝ) (hs : s^2=1) :
    (s*a)^2+b^2+c^2=a^2+b^2+c^2 := by
  linear_combination a^2*hs

theorem wedge (a x y z u v : ℝ) :
    a*x*(y*v-z*u)-a*y*(x*v-z*0)+a*z*(x*u-y*0)=0 := by ring

theorem split (a b c d x y z w : ℝ) :
    a+b+c+x+y+z+d+w = b+y+d+(a+c+x+z+w) ∧
    a+b+c+x+y+z+d+w = a+x+w+(b+c+y+z+d) := by
  constructor <;> ring

theorem replace (f g u v : ℝ) (h : |f|+u ≤ |g|+v) (s : ℝ)
    (hs : |s| ≤ 1) : s*f+u ≤ |g|+v := by
  have a := le_abs_self (s*f)
  rw [abs_mul] at a
  linarith [mul_le_mul_of_nonneg_right hs (abs_nonneg f)]

theorem reduction (first second third B : ℝ)
    (h₁ : first ≤ second) (h₂ : second ≤ third) (h₃ : third ≤ B) :
    first ≤ B := h₁.trans (h₂.trans h₃)

theorem volume (a b c : ℝ) (ha : |a| ≤ c) (hb : |b| ≤ c) :
    |(a-b)/2| ≤ c := by
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith [abs_sub a b]

end DiscreteGeometry.OneFan
