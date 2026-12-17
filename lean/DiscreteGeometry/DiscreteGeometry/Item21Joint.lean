import Mathlib

namespace DiscreteGeometry.Joint

theorem count (x y a b p q : ℤ) (hx : x=p-a) (hy : y=q-b) :
    1-a-b+p+q=1+x+y := by omega

theorem inversion (p : ℕ) :
    2*(∑ i ∈ Finset.range p, (i+1)) = p*(p+1) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

theorem bonus (p z s l : ℝ) (hz : z=0 ∨ z=1) (hp : p*z=0) :
    -s*p^2+l*p = -s*(p-z)^2+l*(p-z)+(s+l)*z := by
  have he : z^2=z := by rcases hz with h|h <;> rw [h] <;> norm_num
  linear_combination s*he - 2*s*hp

theorem recurrence (u v w x y z c s : ℝ)
    (h : u+w-2*c*v=2*s*((1+x+y)+(1+y+z))) :
    (u-2*s*x)+(w-2*s*z)-2*c*(v-2*s*y)=4*s+4*s*(1+c)*y := by
  linear_combination h

theorem slope (u v w a b x A d s : ℝ) (hx : b-a=x)
    (h : u+w-2*v = 4*s+2*A*x-d*v) (ha : 0 < A) :
    (b+(v-w)/(2*A))-(a+(u-v)/(2*A))=(d*v-4*s)/(2*A) := by
  field_simp
  linear_combination -h + 2*A*hx

theorem no_pair (u v w s d A B : ℝ) (_hs : 0 < s)
    (hb : B ≤ 1.01*s) (hd : d*v ≤ 1.96*s)
    (h : 4*s+2*A-d*v ≤ u+w-2*v)
    (hl : u-v ≤ A+B) (hr : w-v ≤ A+B) : False := by linarith

theorem center (x y a d : ℝ) (hs : -0.35 ≤ y-x)
    (ha : |a-x| ≤ 0.63) (hd : |d-y| ≤ 0.63) : -2 < d-a := by
  linarith [(abs_le.mp ha).2, (abs_le.mp hd).1]

theorem second (x y a d : ℝ) (hs : -0.70 ≤ y-x)
    (ha : |a-x| ≤ 0.63) (hd : |d-y| ≤ 0.63) : -2 < d-a := by
  linarith [(abs_le.mp ha).2, (abs_le.mp hd).1]

theorem clip (a b x y : ℤ) (ha : a ≤ b+1) (hx : x ≤ y+1) :
    min a x ≤ min b y + 1 ∧ max a x ≤ max b y + 1 := by omega

theorem envelope (i : ℕ) :
    (i+1+1)/2 ≤ (i+1)/2+1 ∧ (i+2+1)/2 = (i+1)/2+1 := by omega

theorem vacant (a b : ℤ)
    (hs : -1 ≤ a+b) : ¬ (a = -1 ∧ b = -1) := by omega

theorem slope_bound (A s v d : ℝ) (ha : 0 < A) (_hs : 0 < s)
    (hl : 3.99*s ≤ A) (hv : 1.21*s ≤ d*v) :
    -0.35 ≤ (d*v-4*s)/(2*A) := by
  rw [le_div_iff₀ (by positivity : 0 < 2*A)]
  linarith

end DiscreteGeometry.Joint
