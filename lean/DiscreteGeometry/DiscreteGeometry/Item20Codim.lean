import Mathlib

namespace DiscreteGeometry.Codim

theorem pair (q k i : ℝ) (hi : 0 ≤ i) (hk : i ≤ k-1) :
    q*(q-k+1) ≤ (q-i)*(q-(k-1-i)) := by
  nlinarith [mul_nonneg hi (sub_nonneg.mpr hk)]

theorem finite_ratio (b q n : ℝ) (hb : 0 < b) (hq : 0 < q)
    (hn : 0 < n) (hu : n ≤ (b+1)*(q+1)) :
    b/(b+1)*(q/(q+1)) ≤ b*q/n := by
  rw [div_mul_div_comm]
  exact div_le_div_of_nonneg_left (by positivity) hn hu

theorem transfer (a x : ℝ) (k : ℕ) (h : 0 ≤ x)
    (base : (k:ℝ)*x^k < a^k) (step : ((k:ℝ)+1)*x ≤ k*a)
    (ha : 0 < a) : ((k:ℝ)+1)*x^(k+1) < a^(k+1) := by
  rw [pow_succ, pow_succ]
  nlinarith only [mul_le_mul_of_nonneg_right step (pow_nonneg h k),
    mul_lt_mul_of_pos_right base ha]

theorem grow (x : ℝ) (r : ℕ) (hx : 0 < x) (ha : x ≤ 157/100)
    (h0 : (r:ℝ)*x^r*(157/100) < (157/100)^r)
    (h1 : ((r:ℝ)+1)*x ≤ r*(157/100)) :
    ∀ k : ℕ, r ≤ k → (k:ℝ)*x^k*(157/100) < (157/100)^k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact h0
  | succ k hk ih =>
    have t : (r:ℝ) ≤ k := by exact_mod_cast hk
    have step : ((k:ℝ)+1)*x ≤ k*(157/100) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr t) (sub_nonneg.mpr ha)]
    rw [pow_succ, pow_succ]
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_right step (pow_nonneg hx.le k),ih]

theorem small :
    (1086/1000:ℝ)^4 < (32/27)^2 ∧
    (1086/1000:ℝ)^5 < ((3*(314/100))^2*5/16^2)^4/5 ∧
    (1086/1000:ℝ)^6 < (8^2*6/15^2)^5/6 := by norm_num

theorem from_seven (k : ℕ) (h : 7 ≤ k) :
    (k:ℝ)*(1086/1000)^k*(157/100) < (157/100)^k :=
  grow _ 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k h

theorem from_thirty (k : ℕ) (h : 30 ≤ k) :
    (k:ℝ)*(13805/10000)^k*(157/100) < (157/100)^k :=
  grow _ 30 (by norm_num) (by norm_num) (by norm_num) (by norm_num) k h

theorem constants :
    (1:ℝ) < 1086/1000*(39/40)^2*(40/41)*(160/161) ∧
    (1:ℝ) < 13805/10000*(9/10)*(8/9)*(10/11)*(270/271) ∧
    (1:ℝ) < 1563/1000*(8/9)*(4/5)*(9/10)*(10240/10241) := by norm_num

theorem sizes (n k : ℕ) :
    (1640*k ≤ n → 40*k ≤ n/41) ∧
    (99*k ≤ n → 9*k ≤ n/11) ∧
    (50*k ≤ n → 5*k ≤ n/10) := by omega

theorem high_base : (2048:ℕ)*1563^2048*157 < 1570^2048*100 := by decide +kernel

theorem ratio_pair (r k : ℝ) (h : k ≥ 3) (hr : r ≥ 0) (ht : r ≤ 1) :
    0 ≤ (1-r/k) := by
  rw [sub_nonneg]
  exact (div_le_iff₀ (by linarith : 0 < k)).mpr (by linarith)

end DiscreteGeometry.Codim
