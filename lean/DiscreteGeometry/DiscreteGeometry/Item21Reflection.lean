import Mathlib

namespace DiscreteGeometry.Reflection

theorem degree_bound (k n phi : ℝ) (hn : 4 ≤ n) (hp : 0 < phi)
    (hk : 4096*n^3 ≤ k^2) (ht : 32*k^4 ≤ 81*phi^5) : 28*n < phi := by
  by_contra! h
  have hc := pow_le_pow_left₀ hp.le h 5
  have hd := pow_le_pow_left₀ (show 0 ≤ 4096*n^3 by positivity) hk 2
  have he := mul_le_mul_of_nonneg_right hn (show 0 ≤ n^5 by positivity)
  linarith [show 0 < n^5 by positivity]

theorem overlap (n a b u l : ℝ) (hn : 0 < n)
    (ha : 3*a/4 ≤ 1.02*n) (hb : 3*b/4 ≤ 1.02*n)
    (hw : 6*n/25*(u-l) ≤ a+b) : u-l < 12 := by
  apply lt_of_mul_lt_mul_right _ hn.le
  linarith

theorem gap_induction (n : ℕ) (f : ℕ → ℝ)
    (h : ∀ d, 0 < d → d < n →
       2*(∑ i ∈ Finset.Ico 1 d, f i)+f d=0) :
    ∀ d, 0 < d → d < n → f d=0 := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro hd hn
    have hz : (∑ i ∈ Finset.Ico 1 d, f i)=0 := by
      apply Finset.sum_eq_zero
      intro i hi
      obtain ⟨a,b⟩ := Finset.mem_Ico.mp hi
      exact ih i b a (b.trans hn)
    linarith [h d hd hn]

/-- If two distinct relative lists differ on a reflection-invariant set
and each is comparable to its own reversal, they are reversals. -/
theorem reversal {ι : Type*} (r : ι → ι) (x y : ι → ℝ)
    (h : ∀ i, y i-x i=0 ∨ y i-x i=2)
    (hs : ∀ i, y i-x i=y (r i)-x (r i))
    (hd : ∃ i, y i-x i=2)
    (hx : ∀ i, |x i+x (r i)| ≤ 2)
    (hy : ∀ i, |y i+y (r i)| ≤ 2)
    (cx : (∀ i, x i+x (r i) ≤ 0) ∨ (∀ i, 0 ≤ x i+x (r i)))
    (cy : (∀ i, y i+y (r i) ≤ 0) ∨ (∀ i, 0 ≤ y i+y (r i))) :
    ∀ i, y i = -x (r i) := by
  obtain ⟨j,hj⟩ := hd
  have nx : ∀ i, x i+x (r i) ≤ 0 := by
    rcases cx with c|c
    · exact c
    · exfalso; linarith [c j, (abs_le.mp (hy j)).2, hs j]
  have py : ∀ i, 0 ≤ y i+y (r i) := by
    rcases cy with c|c
    · exfalso; linarith [c j, (abs_le.mp (hx j)).1, hs j]
    · exact c
  intro i
  rcases h i with hi|hi
  · linarith [nx i, py i, hs i]
  · linarith [(abs_le.mp (hx i)).1, (abs_le.mp (hy i)).2, hs i]

end DiscreteGeometry.Reflection
