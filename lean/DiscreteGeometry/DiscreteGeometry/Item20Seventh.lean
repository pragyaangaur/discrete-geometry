import Mathlib

namespace DiscreteGeometry.ShortSeventh

theorem strict (A R C Y : ℝ) (ha : 0 < A) (hc : 0 ≤ C)
    (h : A ≤ Y) (hp : C < A*R) : C < Y*R := by
  exact hp.trans_le (mul_le_mul_of_nonneg_right h
    (nonneg_of_mul_nonneg_right (hc.trans hp.le) ha))

theorem excludeEquality (D E M B Y t : ℝ) (hy : Y*(E-Y)=B)
    (hdef : Y*(D-Y*(E-M-Y)) ≤ 2*|t|)
    (hcert : M*B+2*|t| < Y*(D+E*M-B)) : False := by
  nlinarith [congrArg (fun x : ℝ => M*x) hy,congrArg (fun x : ℝ => Y*x) hy]

theorem derivative (x y v w : ℝ) :
    x^2*(x*v+y*w) - (x*y^2*v + x^2*y*w) = x*(x^2-y^2)*v := by ring

theorem diagonalDerivative (a b : ℝ) :
    ((a+b)^2-(a-b)^2)/4 = a*b := by ring

theorem rootReduction (Y E B P Q R : ℝ) (h : Y*(E-Y)=B) :
    Y^2*P-2*Y*Q+R=Y*(E*P-2*Q)+(R-B*P) := by
  rw [← h]
  ring

theorem endpoints (E Y U V : ℝ) (h1 : 9*E ≤ 10*Y) (h2 : Y ≤ E)
    (ha : 0 < 9*E*U+10*V) (hb : 0 < 10*E*U+10*V) :
    0 < Y*U+V := by
  rcases le_total 0 U with h | h
  · nlinarith [mul_le_mul_of_nonneg_right h1 h]
  · nlinarith [mul_le_mul_of_nonpos_right h2 h]

open Matrix
abbrev V := Fin 3 → ℝ

theorem adjacent (h v t : V) (r : ℝ) (hh : h - v ⨯₃ t = r • v) :
    (h - 2 • (v ⨯₃ t)) ⬝ᵥ (h - 2 • (v ⨯₃ t)) = h ⬝ᵥ h := by
  have h0 := congrArg (fun x : V => x ⬝ᵥ (v ⨯₃ t)) hh
  simp only [sub_dotProduct, smul_dotProduct, dot_self_cross, smul_zero] at h0
  rw [two_smul]
  simp only [sub_dotProduct,dotProduct_sub,add_dotProduct,dotProduct_add]
  rw [dotProduct_comm (v ⨯₃ t) h]
  linarith

theorem exceptional (a b c : ℝ) :
    (a+b+c)*(a*b+a*c+b*c)-a*b*c=(a+b)*(a+c)*(b+c) := by ring

end DiscreteGeometry.ShortSeventh
