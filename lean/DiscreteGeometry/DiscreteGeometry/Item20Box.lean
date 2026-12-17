import Mathlib

/-! Residual interpolation and conversion from weights to six lengths. -/
namespace DiscreteGeometry.BoxSix
open Finset

theorem residual {ι : Type*} [Fintype ι] (w c z : ι → ℝ) (a : ℝ)
    (hc : ∑ i, w i * c i * z i = a) (hz : ∑ i, w i * z i ^ 2 = 1) :
    ∑ i, w i * (c i - a*z i)^2 = (∑ i, w i * c i ^ 2) - a^2 := by
  calc
    _ = ∑ i, (w i * c i ^ 2 - 2*a*(w i*c i*z i) + a^2*(w i*z i^2)) :=
      sum_congr rfl (by intros;ring)
    _ = _ := by rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, hc, hz]; ring

theorem mix {ι : Type*} [Fintype ι] (p residual energy upper : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (h : ∀ i, energy i - upper i ≤ residual i) :
    (∑ i, p i * energy i) - (∑ i, p i * residual i) ≤ ∑ i, p i * upper i := by
  rw [← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left (by linarith [h i]) (hp i)

theorem convolution {ι : Type*} [Fintype ι] (p u e g f : ι → ℝ) :
    (∑ i, p i*u i) * ((∑ i, p i*e i) - ∑ i, p i*u i) -
      (∑ i, p i*g i)*(∑ i, p i*f i) =
      ∑ i, ∑ j, p i*p j*(u i*(e j-u j)-g i*f j) := by
  rw [← sum_sub_distrib, sum_mul, sum_mul, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [mul_sum, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intros
  ring

theorem coefficient_test {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (v : ι → ℝ) (code : ι → κ) (wt : κ → ℝ) (hw : ∀ k, 0 ≤ wt k)
    (h : ∀ k, 0 ≤ ∑ i, if code i = k then v i else 0) :
    0 ≤ ∑ i, wt (code i) * v i := by
  have hs := sum_nonneg (s := univ) (fun k _ => mul_nonneg (hw k) (h k))
  simp only [mul_sum, mul_ite, mul_zero] at hs
  rw [sum_comm] at hs
  simpa using hs

theorem upper_root (u y e h : ℝ) (hy : y^2-e*y+h = 0)
    (hl : e ≤ 2*y) (hu : 0 ≤ u*(e-u)-h) : u ≤ y := by
  by_contra! he
  nlinarith [mul_pos (sub_pos.mpr he) (show 0 < u+y-e by linarith)]

theorem phase_floor (m : ℝ) (hm : 8*m^2-40*m+16 = 0) (h : 5 ≤ 2*m) :
    9/2 < m := by
  by_contra! he
  nlinarith [mul_nonneg (show 0 ≤ 9/2-m by linarith) (show 0 ≤ m-1/2 by linarith)]

theorem ratio_bound (m r q : ℝ) (hm : 9/2 ≤ m) (hr : 9 ≤ r)
    (hq : 1 ≤ 2*q*(m+r)) :
    297/65 * (q + 1/(m+1)) ≤ r*(q + 1/(m+r)) := by
  have h1 : 0 < m+1 := by linarith
  have h2 : 0 < m+r := by linarith
  have step : 297/65*(3*m+1+2*r) ≤ 3*r*(m+1) := by
    nlinarith [mul_nonneg (show 0 ≤ m-9/2 by linarith) (show 0 ≤ r-9 by linarith)]
  have aux := mul_nonneg (show 0 ≤ 2*q*(m+r)-1 by linarith)
    (mul_nonneg (show 0 ≤ r-297/65 by linarith) h1.le)
  field_simp
  linarith

end DiscreteGeometry.BoxSix
