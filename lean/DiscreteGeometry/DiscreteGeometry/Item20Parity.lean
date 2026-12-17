import Mathlib

namespace DiscreteGeometry.Parity

-- Evaluating the first and second moment at a separating functional.
theorem isolate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b f g : ι → ℝ) (j : ι)
    (h₂ : ∑ i, b i * f i * g i = 0)
    (hs : ∀ i, i ≠ j → f i = 0 ∨ g i = 0)
    (hf : f j ≠ 0) (hg : g j ≠ 0) : b j = 0 := by
  have h := h₂
  rw [Finset.sum_eq_single j] at h
  · exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hg)).resolve_right hf
  · intro i _ hi
    rcases hs i hi with h | h <;> simp [h]
  · simp

theorem mixed_test {ι : Type*} [Fintype ι]
    (b f g : ι → ℝ) (c : ℝ)
    (h₁ : ∑ i, b i * f i = 0)
    (h₂ : ∑ i, b i * f i * g i = 0) :
    ∑ i, b i * f i * (g i - c) = 0 := by
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, h₁, h₂]
  ring

theorem strain_zero (M S : ℝ) (hp : 0 < M) (hs : 0 ≤ S)
    (h : 9*M*S ≤ 0) : S = 0 := by
  nlinarith

theorem half_turn (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hx' : x ≤ 27/200) (hy' : y ≤ 27/200) :
    x^2+x*y+y^2 ≤ 3*(27/200:ℝ)^2 := by
  nlinarith [mul_le_mul hx' hy' hy (by norm_num : (0:ℝ) ≤ 27/200)]

theorem atom (x : ℝ) (h : x ≤ 1-Real.sqrt 3/2) : x ≤ 27/200 := by
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), Real.sqrt_nonneg 3]

theorem impossible (d k : ℝ) (hk : 1/30 < k^2)
    (h₁ : d^2 ≤ 3*(27/200:ℝ)^2) (h₂ : 27*k^2 ≤ 16*d^2) : False := by
  linarith

theorem two_steps {α : Type*} (f : ℕ → α) (N : ℕ)
    (h : ∀ i : ℕ, i+2 < N → f (i+2) = f i)
    (j : ℕ) (hj : j < N) : f j = f (j%2) := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases h0 : j < 2
    · rw [Nat.mod_eq_of_lt h0]
    have e : j - 2 + 2 = j := by omega
    have he := h (j-2) (by omega)
    rw [e] at he
    rw [he, ih (j-2) (by omega) (by omega), show (j-2)%2 = j%2 by omega]

theorem moment_bound (M R : ℝ) (hm : 0 < M)
    (h : (9*M/2) * R ≤ 6*M) : R ≤ 4/3 := by
  by_contra! hh
  nlinarith [mul_lt_mul_of_pos_left hh hm]

theorem covariance (a b : ℝ)
    (ha : 3/4 ≤ a) (hb : 1/4 ≤ b) (hc : b ≤ 1)
    (h : (a+b/3)^2 ≤ (4/3)*(1/2+b^2/6)) : False := by
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ a+3/4+2*b/3 by linarith),
    mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hc)]

theorem triple (a b : ℝ)
    (ha : 0 ≤ a) (ha' : 3/4 ≤ a^2) (hb : 0 ≤ b) (hc : b ≤ 1)
    (h : (a+b/3)^2 ≤ (4/3)*(1/2+b^2/6)) : False := by
  have hm : 3/4 ≤ a := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hm) hb, mul_nonneg hb (sub_nonneg.mpr hc)]

end DiscreteGeometry.Parity
