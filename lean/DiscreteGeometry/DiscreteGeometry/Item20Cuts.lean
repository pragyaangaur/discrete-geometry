import Mathlib

namespace DiscreteGeometry.CutSix

/-- A linear functional maximized on a sphere cannot point backwards. -/
theorem forward (p q r : ℝ) (h : p - q ≤ p + q) (hr : 0 < r) :
    0 ≤ q/r := by
  exact div_nonneg (by linarith) hr.le

theorem sameSign (a b g : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (0 ≤ a*g ∧ 0 ≤ b*g) ∨ (a*g ≤ 0 ∧ b*g ≤ 0) := by
  rcases le_total 0 g with h | h
  · exact Or.inl ⟨mul_nonneg ha h,mul_nonneg hb h⟩
  · exact Or.inr ⟨mul_nonpos_of_nonneg_of_nonpos ha h,mul_nonpos_of_nonneg_of_nonpos hb h⟩

theorem joined (p q a b : ℝ) (hab : a^2+b^2=1) :
    (a*p+b*q)^2 ≤ p^2+q^2 := by
  nlinarith [sq_nonneg (a*q-b*p),congrArg (fun t : ℝ => t*(p^2+q^2)) hab]

theorem gap (p q r s : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hr : 0 ≤ r) (hs : 0 ≤ s) :
    p*r+q*s ≤ (p+q)*(r+s) := by
  nlinarith [mul_nonneg hp hs, mul_nonneg hq hr]

theorem lower (E Y B : ℝ) (h : Y*(E-Y)=B) (hY : 9*E ≤ 10*Y)
    (hz : Y ≤ E) : 9*E^2-10*B ≤ 9*E*Y := by
  nlinarith [mul_le_mul_of_nonneg_right hY (sub_nonneg.mpr hz)]

theorem polynomial (E Y B M H : ℝ) (hE : 0 < E) (hM : 0 ≤ M)
    (h : Y*(E-Y)=B) (hY : 9*E ≤ 10*Y) (hz : Y ≤ E)
    (hc : 0 ≤ (9*E^2-10*B)*M+9*E*(H-B)) : B ≤ Y*M+H := by
  apply (mul_le_mul_iff_right₀ (show 0 < 9*E by positivity)).mp
  nlinarith [mul_le_mul_of_nonneg_right (lower E Y B h hY hz) hM]

theorem compare (E Y B M H U : ℝ) (hE : 0 < E) (hM : 0 ≤ M)
    (h : Y*(E-Y)=B) (hY : 9*E ≤ 10*Y) (hz : Y ≤ E)
    (hc : 0 ≤ (9*E^2-10*B)*M+9*E*(H-B))
    (hu : H ≤ U*(E-M-U)) : U ≤ Y := by
  by_contra! hlt
  have hp : 0 < U+Y+M-E := by linarith
  nlinarith [mul_pos (sub_pos.mpr hlt) hp, polynomial E Y B M H hE hM h hY hz hc]

theorem certificate {ι : Type*} [Fintype ι] (a t : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (ht : ∀ i, 0 ≤ t i)
    (i : ι) (hi : 0 < a i) (h : 0 < t i) : 0 < ∑ j, a j*t j := by
  exact Finset.sum_pos' (fun j _ => mul_nonneg (ha j) (ht j))
    ⟨i,Finset.mem_univ i,mul_pos hi h⟩

end DiscreteGeometry.CutSix
