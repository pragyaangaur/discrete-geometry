import Mathlib

/-! Bounds used to count excess in packings of odd multiples of three. -/
namespace DiscreteGeometry.OddSharp

theorem wedge_count (d : ℕ) (h : 1 ≤ d) (hu : d ≤ 6) :
    2*d + (if d = 1 then 1 else 0) ≤ d.choose 2 + 3 := by
  interval_cases d <;> decide

theorem tree_count {V : Type*} [Fintype V] (deg : V → ℕ) (n : ℕ)
    (hn : Fintype.card V = n)
    (hs : (∑ i, deg i) + 1 = n + (n-1))
    (hd : ∀ i, 1 ≤ deg i) (hu : ∀ i, deg i ≤ 6) :
    n + ∑ i, (if deg i = 1 then 1 else 0) ≤ (∑ i, (deg i).choose 2) + 4 := by
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => wedge_count (deg i) (hd i) (hu i))
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, hn, smul_eq_mul] at h
  omega

theorem forbidden_charge (u v w z : ℝ)
    (hu : u = 0 ∨ u = 1) (hv : v = 0 ∨ v = 1)
    (hw : w = 0 ∨ w = 1) (h : w = 1 → u+v=1)
    (h₀ : u+v = 0 → 0 ≤ z) (h₁ : u+v = 1 → 1 ≤ 4*z)
    (h₂ : u+v = 2 → 1 ≤ 2*z) (h₃ : w = 1 → 1 ≤ z) :
    u+v+3*w ≤ 4*z := by
  rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;>
    rcases hw with rfl|rfl <;> norm_num at * <;> linarith

theorem wedge_height (a b D eps t : ℝ) (hd : D^2 = 3/4)
    (h : 1+t^2-eps ≤ (D-a)^2+(1/2+b)^2)
    (h' : 1+t^2-eps ≤ (D+a)^2+(1/2+b)^2)
    (he : a^2+b^2 ≤ eps) :
    t^2-2*eps ≤ b := by nlinarith

theorem charge_total (g b w f z : ℝ)
    (hw : g+b-4-21*b ≤ w) (hf : 3*g-6*b ≤ f)
    (hz : f+3*w ≤ 4*z) :
    3/2*(g+b)-3-18*b ≤ z := by linarith

theorem absorb (b n t c D A B : ℝ)
    (h : D*(n-2-12*b)*t^2 - c ≤ A)
    (h' : 12*D*b*t^2 ≤ B) :
    D*n*t^2-2*D*t^2-c ≤ A+B := by linarith

theorem period_clearance (t x y D : ℝ)
    (ht : 0 < t)
    (hD : D^2 = 3/4) (hD' : 0 < D)
    (hx : |x| ≤ 100*t^3) (hy : 1+t^2+300*t^3 ≤ y) :
    1+t^2+90*t^3 ≤ (D+x)^2+(y-1/2)^2 := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hx
  have hu : D ≤ 1 := by nlinarith
  have hl : -100*t^3 ≤ D*x := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) (pow_nonneg ht.le 3)]
  nlinarith [sq_nonneg (y-1), sq_nonneg x, pow_pos ht 3]

end DiscreteGeometry.OddSharp
