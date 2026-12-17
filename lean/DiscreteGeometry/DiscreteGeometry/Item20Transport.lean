import Mathlib

namespace DiscreteGeometry.Transport
set_option autoImplicit false

theorem tangent (a b : ℝ) : Real.exp a * (b-a) ≤ Real.exp b - Real.exp a := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (b-a)) (Real.exp_pos a).le
  rw [← Real.exp_add, show a+(b-a)=b by ring] at h
  linarith

theorem allocation {ι : Type*} (s : Finset ι) (a : ℝ) (b q : ι → ℝ)
    (hq : ∀ i ∈ s, 0 ≤ q i)
    (center : ∑ i ∈ s, q i*(b i-a)=0) :
    0 ≤ ∑ i ∈ s, q i*(Real.exp (b i)-Real.exp a) := by
  calc
    0 = Real.exp a * ∑ i ∈ s, q i*(b i-a) := by rw [center,mul_zero]
    _ = ∑ i ∈ s, q i*(Real.exp a*(b i-a)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    _ ≤ _ := Finset.sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (tangent a (b i)) (hq i hi)

noncomputable def weight {κ : Type*} (d : Finset κ) (w : κ → ℝ) (e : κ → ℕ) : ℝ :=
  ∑ k ∈ d, (e k : ℝ)*Real.log (w k)

theorem monomial {κ : Type*} (d : Finset κ) (w : κ → ℝ) (e : κ → ℕ)
    (hw : ∀ k ∈ d, 0 < w k) :
    Real.exp (weight d w e) = ∏ k ∈ d, w k ^ e k := by
  unfold weight
  rw [Real.exp_sum]
  apply Finset.prod_congr rfl
  intro k hk
  rw [Real.exp_nat_mul,Real.exp_log (hw k hk)]

theorem balance {ι κ : Type*} (d : Finset κ) (s : Finset ι)
    (w : κ → ℝ) (q : ι → ℝ) (t : κ → ℕ) (u : ι → κ → ℕ)
    (mom : ∀ k ∈ d, ∑ i ∈ s, q i*((u i k : ℝ)-t k)=0) :
    ∑ i ∈ s, q i*(weight d w (u i)-weight d w t)=0 := by
  unfold weight
  simp_rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro k hk
  calc
    _ = (∑ i ∈ s, q i*((u i k : ℝ)-t k))*Real.log (w k) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    _ = 0 := by rw [mom k hk,zero_mul]

theorem certificate {ι κ : Type*} (d : Finset κ) (s : Finset ι)
    (w : κ → ℝ) (q : ι → ℝ) (t : κ → ℕ) (u : ι → κ → ℕ)
    (hw : ∀ k ∈ d, 0 < w k) (hq : ∀ i ∈ s, 0 ≤ q i)
    (mom : ∀ k ∈ d, ∑ i ∈ s, q i*((u i k : ℝ)-t k)=0) :
    0 ≤ ∑ i ∈ s, q i*((∏ k ∈ d, w k ^ u i k)-(∏ k ∈ d, w k ^ t k)) := by
  have h := allocation s (weight d w t) (fun i => weight d w (u i)) q hq
    (balance d s w q t u mom)
  simp_rw [fun e => monomial d w e hw] at h
  exact h

theorem sum_certificate {ι κ τ : Type*} (d : Finset κ) (s : Finset ι) (r : Finset τ)
    (w : κ → ℝ) (q : τ → ι → ℝ) (t : τ → κ → ℕ) (u : ι → κ → ℕ)
    (hw : ∀ k ∈ d, 0 < w k) (hq : ∀ j ∈ r, ∀ i ∈ s, 0 ≤ q j i)
    (mom : ∀ j ∈ r, ∀ k ∈ d, ∑ i ∈ s, q j i*((u i k : ℝ)-t j k)=0)
    (a : ι → ℝ) (caps : ∀ i ∈ s, ∑ j ∈ r, q j i ≤ a i) :
    ∑ j ∈ r, (∑ i ∈ s, q j i)*(∏ k ∈ d, w k ^ t j k) ≤
    ∑ i ∈ s, a i*(∏ k ∈ d, w k ^ u i k) := by
  calc
    _ ≤ ∑ j ∈ r, ∑ i ∈ s, q j i * (∏ k ∈ d, w k ^ u i k) := by
      apply Finset.sum_le_sum
      intro j hj
      have h := certificate d s w (q j) (t j) u hw (hq j hj) (mom j hj)
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul] at h
      exact sub_nonneg.mp h
    _ ≤ _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro i hi
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (caps i hi)
        (Finset.prod_nonneg (fun k hk => pow_nonneg (hw k hk).le _))

end DiscreteGeometry.Transport
