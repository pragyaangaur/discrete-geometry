import Mathlib

namespace DiscreteGeometry.Radial

theorem transfer (a x M : ℝ) (ha : a=0) (h : M-3*M*a ≤ x) (hx : x ≤ M) :
    x=M := by rw [ha] at h; linarith

theorem outgoing (x : ℝ) (h : 0 ≤ x) (hr : 0 ≤ -x) : x=0 := by linarith

theorem incoming (x y c : ℝ) (hy : c ≤ y) (hr : 0 < 2*x-y) :
    c/2 < x := by linarith

theorem jump (a b c r : ℝ) (ha : c/2 < a) (hb : b=0)
    (hr : |a-b| ≤ r) : c/2 < r := by linarith [le_abs_self (a-b)]

theorem count (I : Finset ℕ) (f : ℕ → ℝ) (c V : ℝ)
    (h : ∀ i ∈ I, c/2 ≤ f i) (hv : ∑ i ∈ I, f i ≤ V) :
    I.card*c ≤ 2*V := by
  have hs := (Finset.sum_le_sum h).trans hv
  rw [Finset.sum_const,nsmul_eq_mul] at hs
  linarith

theorem cone (a b : ℝ) (h : 0 < a+b) (hg : 0 < a-b) : |b| < a := by
  rw [abs_lt]; constructor <;> linarith

theorem cut_height (s x e : ℝ) (h : e ≤ x) (hs : x ≤ s) : e ≤ s := by linarith

theorem norm_pair (p q x : ℝ) (ha : 1/9 ≤ p+q+2*x) (hb : 1/9 ≤ p+q-2*x)
    (hc : p+q+2*x ≤ 1/3) (hd : p+q-2*x ≤ 1/3) :
    1/9+2*|x| ≤ p+q ∧ p+q ≤ 1/3-2*|x| := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]; constructor <;> linarith
  · rw [abs_of_nonpos h]; constructor <;> linarith

theorem inverse_bound (t s a b c : ℝ) (hc : 0 < c)
    (h : c*(t-s) ≤ b-a) : t-s ≤ (b-a)/c := by
  rw [le_div_iff₀ hc]; linarith

end DiscreteGeometry.Radial
