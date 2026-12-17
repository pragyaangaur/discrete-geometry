import Mathlib

namespace DiscreteGeometry.EndLink

theorem fan (a b c d h : ℝ) :
    (a+b*(1+h)+c*(1+h)^2+d*(1+h)^3)+
    (a+b*(1-h)+c*(1-h)^2+d*(1-h)^3)-2*(a+b+c+d)=
    2*(c+3*d)*h^2 := by ring

theorem convex_fan (a b c d h : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    2*(a+b+c+d) ≤ (a+b*(1+h)+c*(1+h)^2+d*(1+h)^3)+
    (a+b*(1-h)+c*(1-h)^2+d*(1-h)^3) := by
  have hf := fan a b c d h
  have hn : 0 ≤ 2*(c+3*d)*h^2 := by positivity
  linarith

theorem joint (M x y A B C D : ℝ) (hx : x ≤ M) (hy : y ≤ M)
    (h1 : x+M=A+D) (h2 : y+M=B+C)
    (hA : 2*M ≤ A+B) (hB : 2*M ≤ C+D) :
    x=M ∧ y=M ∧ A+B=2*M ∧ C+D=2*M := by
  constructor
  · linarith
  refine ⟨by linarith, by linarith, by linarith⟩

theorem balanced_length (a b t : ℝ) (ha : 0 < a) (hb : 0 < b) :
    a*(1+t/a)+b*(1-t/b)=a+b := by field_simp; ring

theorem moments (a b x y t : ℝ)
    (ha : 0 < a) (hb : 0 < b) (ht : t ≠ 0)
    (h : (1+t/a)*x+(1-t/b)*y=x+y) : x/a=y/b := by
  field_simp at h ⊢
  apply mul_left_cancel₀ ht
  linarith

theorem aligned (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (h : a^2=b^2) : a=b := by nlinarith

theorem rank_one (a b c : ℝ) (h : a^2+b^2+c^2=1) (ha : 0 < a)
    (h0 : a^2=1) : a=1 ∧ b=0 ∧ c=0 := by
  have hb : b^2+c^2=0 := by linarith
  exact ⟨by nlinarith,by nlinarith [sq_nonneg c],by nlinarith [sq_nonneg b]⟩

theorem hemisphere (x y a : ℝ) (ha : 0 < a)
    (hx : a*x ≤ 0) (hy : 0 ≤ a*y) : x ≤ 0 ∧ 0 ≤ y := by
  constructor <;> by_contra! h <;> nlinarith

theorem interval_average (s t a F G : ℝ) (hs : F=s*a) (ht : G=t*a) :
    G-F=(t-s)*a := by rw [hs,ht]; ring

end DiscreteGeometry.EndLink
