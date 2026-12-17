import Mathlib

/-! Sector estimates for odd regular polygons with k = 1 mod 6. -/
namespace DiscreteGeometry.First

theorem residue (a m h : ℤ) :
    6*a - m*(6*h+1) = -m + 6*(a-m*h) := by ring

theorem local_demand {ι : Type*} [Fintype ι] (a m : ι → ℤ) (h : ℤ)
    (ha : ∑ i, a i = 6*h+1) (hm : ∑ i, m i = 6) :
    ∑ i, (1-(a i - m i*h)) = (Fintype.card ι : ℤ)-1 := by
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ha, hm,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

theorem large_sector (j : ℤ) (m r i e : ℝ)
    (hj : j ≤ 0) (hr : r ≤ m-3)
    (h : m/2-3*j ≤ i+e) :
    3/4*(1-(j : ℝ)) + r/4 ≤ i/2 + e/2 := by
  have hj' : (j : ℝ) ≤ 0 := by exact_mod_cast hj
  linarith

theorem two_sector (j : ℤ) (i e : ℝ) (hj : j ≤ 0) (he : 0 ≤ e)
    (h : 1-3*j ≤ i+e) :
    3/4*(1-(j : ℝ)) ≤ i/2 + (if j = 0 ∧ i < 3/2 then 1/4 else 0) + e/2 := by
  split_ifs with ha
  · have hj' : (j : ℝ) ≤ 0 := by exact_mod_cast hj
    linarith
  · by_cases hz : j = 0
    · have hi : 3/2 ≤ i := by by_contra! ht; exact ha ⟨hz,ht⟩
      subst j
      norm_num at h ⊢
      linarith
    · have hj' : (j : ℝ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
      linarith

theorem end_exclusion (a : ℤ) (s e : ℝ) (hs : 0 ≤ s) (he : e < 1/4)
    (ha : |s - (3*a-1/2)| ≤ e) : 3/2 ≤ s := by
  obtain ⟨hl,hu⟩ := abs_le.mp ha
  rcases le_or_gt a 0 with h|h
  · have h' : (a : ℝ) ≤ 0 := by exact_mod_cast h
    linarith
  · have h' : (1 : ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
    linarith

theorem transfer {H : Type*} [Fintype H] (rev : Equiv.Perm H)
    (weight grant : H → ℝ) :
    (∑ x, (weight x / 2 + grant x - grant (rev x))) =
      (∑ x, weight x) / 2 := by
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Equiv.sum_comp rev grant,
    add_sub_cancel_right, Finset.sum_div]

theorem area_bound (s t n b D e A : ℝ) (ht : 0 < t) (hb : 0 ≤ b)
    (h : 3/4*(n-2-125*b)-e ≤ s)
    (hA : t*s/3 + 40*t*b - e*t ≤ A - D*n) :
    D*n+n*t/4-t/2-2*|e| * t ≤ A := by
  nlinarith [mul_le_mul_of_nonneg_right h ht.le,
    mul_le_mul_of_nonneg_right (le_abs_self e) ht.le,
    mul_nonneg (abs_nonneg e) ht.le]

theorem balanced (D a b : ℝ) (h : D^2 = 3/4) :
    (1/2-D*a/2+b)^2+(D+a/4)^2 =
    1+b+(-D*a/2+b)^2+(a/4)^2 ∧
    (1/2+D*a/2-b)^2+(D-a/4)^2 =
    1-b+(D*a/2-b)^2+(a/4)^2 := by
  constructor <;> nlinarith

/-- A sector assignment of oriented edge ends after transfer.
A dummy sector of demand zero can collect ends which are not needed. -/
theorem aggregate {H C : Type*} [Fintype H] [Fintype C] [DecidableEq C]
    (rev : Equiv.Perm H) (owner : H → C)
    (weight grant : H → ℝ) (demand : C → ℝ)
    (e : ℝ)
    (local_bound : ∀ c, demand c ≤
      (∑ x, if owner x = c then weight x/2 + grant x - grant (rev x) else 0) + e)
    :
    (∑ c, demand c) ≤ (∑ x, weight x)/2 + Fintype.card C * e := by
  have bound := Finset.sum_le_sum (s := Finset.univ) (fun c _ => local_bound c)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Finset.sum_comm] at bound
  simp at bound
  rw [← Finset.sum_sub_distrib, transfer rev weight grant] at bound
  exact bound

/-- Tilt of a half-step offset for two parallel rows. -/
theorem shear_optimal (D a b : ℝ) (hd : 0 < D)
    (h₁ : 0 ≤ b + 2*D*a)
    (h₂ : 0 ≤ -b + 2*D*(a-1/2)) :
    1/4 ≤ a := by
  apply le_of_mul_le_mul_left _ hd
  linarith

end DiscreteGeometry.First
