import Mathlib

namespace DiscreteGeometry.BlockMask

theorem plane (a b c d u v p t s : ℝ) (h : s^2 < 1) (ht : t^2 ≤ 1) :
    2*t*(p*(u*c-v*a)+s*(a*d-b*c)) ≤
    a^2+b^2+c^2+d^2+t^2*(u^2+v^2)*(p^2/(1-s^2)) := by
  have hd : 0 < 1-s^2 := by linarith
  have hu : 0 ≤ (1-t^2)*s^2*(a^2+c^2) :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr ht) (sq_nonneg _)) (by positivity)
  have hv : 0 ≤ ((1-s^2)*a+t*p*v)^2+((1-s^2)*c-t*p*u)^2 := by positivity
  have hw : 0 ≤ (1-s^2)*((d-t*s*a)^2+(b+t*s*c)^2) := by positivity
  have hz := mul_nonneg hd.le hu
  field_simp
  linarith only [hv,hw,hz]

theorem kernel (a c u v p t : ℝ) :
    2*t*p*(u*c-v*a) ≤ a^2+c^2+t^2*(u^2+v^2)*p^2 := by
  nlinarith [sq_nonneg (a+t*p*v),sq_nonneg (c-t*p*u)]

theorem uniform {ι : Type*} [Fintype ι] (gain cost response : ι → ℝ) (w : ℝ)
    (h : ∀ i, gain i ≤ cost i+w*response i) :
    ∑ i, gain i ≤ (∑ i, cost i)+w*∑ i, response i := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => h i

theorem optimum (a c u v p t : ℝ) (ha : a= -t*p*v) (hc : c=t*p*u) :
    2*t*p*(u*c-v*a)-(a^2+c^2)=t^2*(u^2+v^2)*p^2 := by
  rw [ha,hc]
  ring

theorem transfer (gain cost response base outer w : ℝ)
    (h : gain ≤ cost+w*response) (k : base+w*response < outer) :
    base+gain < outer+cost := by linarith

theorem determinant (x y m h g : ℝ) (hm : 0 < m) (hy : 0 < y)
    (hx : x=(y/m)*(1-g)) (hh : h=x/y) : g=1-m*h := by
  rw [hh,hx]
  field_simp
  ring

theorem coupling (A C m g S : ℝ) (h : g*(A+C)<S)
    (he : S=A+m+C) (ha : 0 < A) (hc : 0 < C) (hm : 0 < m) :
    g*A*C < S^2 := by
  have h₁ := mul_lt_mul_of_pos_right h ha
  have h₂ : 0 < S := by linarith
  by_cases hg : g ≤ 0
  · exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hg ha.le) hc.le) (by positivity)
  push Not at hg
  have : 0 < g*A^2 := by positivity
  nlinarith [mul_lt_mul_of_pos_left (show A<S by linarith) h₂]

theorem extended (t n z : ℝ) :
    t^2*(1+z)+n^2*(z-1) - (1+z)*(t^2-n^2) = 2*z*n^2 := by ring

end DiscreteGeometry.BlockMask
