import Mathlib

namespace DiscreteGeometry.LocalHelix

/-- Defect of the cubic at its positive stationary point. -/
theorem cubic (m b : ℝ) (hb : 3*b^2=1) :
    b*(1-b^2)-m*(1-m^2)=(m-b)^2*(m+2*b) := by
  linear_combination (m-b)*hb

theorem fourier (k : ℤ) (hk : k ≠ 0) (hk' : k ≠ 1) :
    1/(k : ℝ) ≤ 1/2 := by
  by_cases h : k < 0
  · have : (k : ℝ) < 0 := by exact_mod_cast h
    exact (div_nonpos_of_nonneg_of_nonpos (by norm_num) this.le).trans (by norm_num)
  have : (2 : ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
  exact one_div_le_one_div_of_le (by norm_num) this

theorem amplitude (m b a r u : ℝ)
    (hm : |m+b| ≤ 2) (ha : 0.8 ≤ a) (hr : 0 ≤ r)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (h : a^2-r^2=m^2-b^2+u) :
    (a-r)^2 ≤ 13*((m-b)^2+u) := by
  have hm' : (m+b)^2 ≤ 4 := by
    rw [abs_le] at hm
    nlinarith
  have e : (a-r)^2*(a+r)^2 ≤ 8*(m-b)^2+2*u := by
    calc
      _ = ((m-b)*(m+b)+u)^2 := by
        rw [← mul_pow, show (a-r)*(a+r) = (m-b)*(m+b)+u by linarith]
      _ ≤ 2*(m-b)^2*(m+b)^2+2*u^2 := by nlinarith [sq_nonneg ((m-b)*(m+b)-u)]
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hm' (sq_nonneg (m-b))]
  nlinarith [mul_le_mul_of_nonneg_left (show 0.64 ≤ (a+r)^2 by nlinarith) (sq_nonneg (a-r))]

theorem signed_loss (A E p loss : ℝ) (ha : 0 ≤ A) (he : E ≤ 14*A)
    (hp : 0 < p) (hu : p ≤ 22/7) (h : A/4 ≤ 2*p*loss) :
    E/400 ≤ loss := by
  have h0 : 0 ≤ loss := by
    by_contra! hn
    nlinarith [mul_neg_of_pos_of_neg hp hn]
  nlinarith [mul_le_mul_of_nonneg_right hu h0]

theorem small_gap (r d M x : ℝ) (hd : 0 < d)
    (hx : 10*r*d^2 ≤ x+100*d*M) (hn : x < 0) : r*d < 10*M := by
  apply (mul_lt_mul_iff_of_pos_right hd).mp
  nlinarith

theorem seam (r d e x : ℝ) (hr : 0 < r)
    (hx : 10*r*d^2 ≤ x+56*r*e) (hn : x < 0) : d^2 < 6*e := by
  apply (mul_lt_mul_iff_of_pos_left hr).mp
  nlinarith

theorem max_error (m e E : ℝ) (he : 0 < e)
    (h : (m/(2*e))*(m/2)^2 ≤ E) : m^3 ≤ 8*e*E := by
  rw [div_mul_eq_mul_div] at h
  have := (div_le_iff₀ (by positivity : 0 < 2*e)).mp h
  linarith

theorem final_gap (E J A V B : ℝ) (he : 0 ≤ E)
    (hs : J+E/400 ≤ B)
    (ha : A ≤ 18000*(1/10^9)*E+10000*30*8*(1/10^21)*E)
    (hv : 6*V ≤ J+2*A) :
    6*V + E/500 ≤ B := by
  linarith

end DiscreteGeometry.LocalHelix
