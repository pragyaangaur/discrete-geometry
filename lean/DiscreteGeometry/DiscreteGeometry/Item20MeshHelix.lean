import Mathlib

namespace DiscreteGeometry.MeshHelix

theorem velocity (u v w : ℝ) :
    v^2+(u-w)^2/3 ≤ v^2+u^2+w^2/2 := by
  nlinarith [sq_nonneg (2*u+w)]

theorem chord_slope (a b k d : ℝ) (ha : a ≤ -k*d/2)
    (hb : b ≤ -k*d/2) : a+b ≤ -k*d := by linarith

theorem midpoint (x y : ℝ) :
    2*max ((x+y)/2) 0 ≤ max x 0 + max y 0 := by
  rcases le_total ((x+y)/2) 0 with h|h
  · rw [max_eq_right h]
    linarith [le_max_right x (0:ℝ), le_max_right y (0:ℝ)]
  · rw [max_eq_left h]
    linarith [le_max_left x (0:ℝ), le_max_left y (0:ℝ)]

theorem trapezoid (x y d : ℝ) :
    d*(x+y)/2=d*x/2+d*y/2 := by ring

theorem corner (a b c x y z : ℝ) (hab : b-a ≥ (x+y)/2)
    (hbc : c-b ≥ (y+z)/2) : c-a ≥ (x+2*y+z)/2 := by linarith

theorem bridge (k D cross norm cost : ℝ)
    (ha : k*D ≤ cross-norm) (hb : 4*cross ≤ cost+4*norm) :
    4*k*D ≤ cost := by linarith

theorem chord_mix (k D mix G A : ℝ)
    (h1 : 4*k*D ≤ A) (h2 : G+2*k*D ≤ A)
    (h3 : 2*k*mix ≤ G) : 4*k*(2*D+mix) ≤ 3*A := by
  linarith

theorem apex_cost (s t m c : ℝ) (hc : 0 < c) (ht : 0 < t) :
    t*(m*s-c*s^2) ≤ t*m^2/(4*c) := by
  rw [le_div_iff₀ (by positivity : 0 < 4*c)]
  nlinarith [mul_nonneg ht.le (sq_nonneg (2*c*s-m))]

theorem giant (t h m c : ℝ) (hc : 0 < c) (ht : 0 < t)
    (hm : 0 ≤ m) (hh : h ≤ t) (hl : c*t^2 ≤ m) :
    h*m ≤ m^2/(c*t) := by
  rw [le_div_iff₀ (by positivity : 0 < c*t)]
  nlinarith [mul_le_mul_of_nonneg_right hl hm,
    mul_le_mul_of_nonneg_right hh (show 0 ≤ c*t*m by positivity)]

theorem frame (p q v u c : ℝ) (hp : 0 < p) (hq : 0 < q)
    (hc : 2*c^2 ≤ p*q) :
    (p*v-c*u)^2/p+(q*v+c*u)^2/q ≤ (p+q)*(v^2+u^2/2) := by
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hc
    (show 0 ≤ (p+q)*u^2 by positivity)]

theorem strict (E D Q : ℝ) (he : 0 ≤ E) (hq : 0 ≤ Q)
    (hd : D ≤ 3*E/4) (hv : Q+E ≤ D) : Q=0 ∧ E=0 := by
  constructor <;> linarith

end DiscreteGeometry.MeshHelix
