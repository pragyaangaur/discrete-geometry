import Mathlib

/-! Sector estimates for odd regular polygons with k = 5 mod 6. -/
namespace DiscreteGeometry.Fifth

theorem residue (a m h : ℤ) :
    6*a - m*(6*h+5) = m + 6*(a-m*(h+1)) := by ring

theorem local_demand {ι : Type*} [Fintype ι] (a m : ι → ℤ) (h : ℤ)
    (ha : ∑ i, a i = 6*h+5) (hm : ∑ i, m i = 6) :
    ∑ i, (1+(a i - m i*(h+1))) = (Fintype.card ι : ℤ)-1 := by
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ha, hm,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

theorem regular_sector (j : ℤ) (m o i e r : ℝ)
    (ho : 0 ≤ o) (he : 0 ≤ e)
    (h : r ≤ (m-2)/2)
    (ha : m/2 + 3*j ≤ o-i+e)
    (none : j < 0 → r = 0) :
    1 + (j : ℝ) + r + (if 0 ≤ j then i else 0) ≤ o + e := by
  by_cases hj : 0 ≤ j
  · rw [ite_eq_left hj]
    have hj' : 0 ≤ (j : ℝ) := by exact_mod_cast hj
    linarith
  · rw [ite_eq_right hj, none (by omega)]
    have hj' : (j : ℝ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
    linarith

theorem single_sector (j : ℤ) (o e : ℝ) (he' : e < 1/4)
    (ho : 0 ≤ o) (h : |o-(1/2 + 3*j)| ≤ e) :
    0 ≤ j ∧ 1+(j : ℝ) ≤ o + (if j = 0 then 1/2 else 0) + e := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  have hj : 0 ≤ j := by
    by_contra hn
    have ha : (j : ℝ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
    linarith
  refine ⟨hj, ?_⟩
  by_cases h0 : j = 0
  · subst j; norm_num at *; linarith
  · rw [ite_eq_right h0]
    have hj' : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
    linarith

theorem endpoint (j : ℤ) (o l e : ℝ) (he : e < 1/4)
    (ho : 0 ≤ o) (hl : |l-1/2| ≤ e)
    (h : o-l ≤ 1 + 3*j + e) : 0 ≤ j := by
  obtain ⟨_,hl'⟩ := abs_le.mp hl
  by_contra hn
  have ha : (j : ℝ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
  linarith

theorem sum_demand {ι : Type*} [Fintype ι]
    (d o r i u : ι → ℝ) (e b s : ℝ)
    (h : ∀ x, d x + r x + i x ≤ o x + u x + e)
    (hcap : (∑ x, o x) + (∑ x, u x) ≤ 2*s + (∑ x, r x) + (∑ x, i x) + b) :
    (∑ x, d x) ≤ 2*s + b + Fintype.card ι * e := by
  have h' := Finset.sum_le_sum (s := Finset.univ) (fun x _ => h x)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h'
  linarith

theorem area_bound (s t n b D e A : ℝ) (ht : 0 < t) (hb : 0 ≤ b)
    (h : n-2-200*b-e ≤ 2*s)
    (hA : t*s/3 + 40*t*b - e*t ≤ A - D*n) :
    D*n+n*t/6-t/3-2*|e| * t ≤ A := by
  nlinarith [mul_le_mul_of_nonneg_right h ht.le,
    mul_le_mul_of_nonneg_right (le_abs_self e) ht.le,
    mul_nonneg (abs_nonneg e) ht.le]

end DiscreteGeometry.Fifth
