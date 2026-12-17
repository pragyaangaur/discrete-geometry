import Mathlib

namespace DiscreteGeometry.Height

theorem switch (M a b A B : ℝ) (hm : 0 < M)
    (ha : M-3*M*a ≤ A) (hb : M-3*M*b ≤ B)
    (hA : A ≤ M) (hB : B ≤ M) : 0 ≤ a ∧ 0 ≤ b := by
  constructor <;> by_contra! h <;> nlinarith

theorem cycle (M a b C : ℝ) (h : M-3*M*(a+b) ≤ C)
    (hc : C ≤ M) (hz : a+b=0) : C=M := by rw [hz] at h; linarith

theorem chord (x : ℝ) (hx : 0 ≤ x) (hu : x ≤ 1) : x^2 ≤ x := by nlinarith

theorem gram (a b c d : ℝ) :
    (a*d-b*c)^2=(a^2+c^2)*(b^2+d^2)-(a*b+c*d)^2 := by ring

theorem centered (a b c d t : ℝ) :
    a*(d-t*c)-c*(b-t*a)=a*d-b*c := by ring

theorem interval (t : ℝ) : t*(1-t) ≤ 1/4 := by nlinarith [sq_nonneg (t-1/2)]

theorem area (a b c d t : ℝ)
    (hx : a^2+c^2 ≤ 1/3) (hy : (b-t*a)^2+(d-t*c)^2 ≤ t*(1-t)/3) :
    |a*d-c*b| ≤ 1/6 := by
  have he : (a*d-c*b)^2 = (a^2+c^2)*((b-t*a)^2+(d-t*c)^2) -
      (a*(b-t*a)+c*(d-t*c))^2 := by ring
  have hu : (b-t*a)^2+(d-t*c)^2 ≤ 1/12 := by linarith [interval t]
  have hp := mul_le_mul hx hu (by positivity) (by norm_num)
  have ha : (a*d-c*b)^2 ≤ (1/6:ℝ)^2 := by
    nlinarith [sq_nonneg (a*(b-t*a)+c*(d-t*c))]
  exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩

theorem cancel_faces (a b c d x y : ℝ) :
    (a*d-c*b)-(a*y-c*x)=a*(d-y)-c*(b-x) := by ring

theorem numerical : 1/6 < 1/(Real.sqrt 3*Real.pi) := by
  have ht : Real.sqrt 3 < 7/4 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  rw [div_lt_div_iff₀ (by norm_num : (0:ℝ) < 6) (by positivity)]
  nlinarith [Real.pi_lt_d2, Real.pi_pos]

theorem pressure (M : ℝ) (h : 1/(Real.sqrt 3*Real.pi) ≤ 3*M)
    (hu : 3*M ≤ 1/6) : False := by linarith [numerical]

theorem fiber (a b c d : ℝ) (ha : a ≤ b) (hc : c ≤ d) :
    b-c-(a-d)=(b-a)+(d-c) ∧ 0 ≤ b-c-(a-d) := by constructor <;> linarith

theorem graph (c s t x y : ℝ) (hc : 0 < c) (h : c*(t-s) ≤ y-x) :
    t-s ≤ (y-x)/c := by rw [le_div_iff₀ hc]; linarith

end DiscreteGeometry.Height
