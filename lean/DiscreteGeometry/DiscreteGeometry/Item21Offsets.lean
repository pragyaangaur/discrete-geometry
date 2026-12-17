import Mathlib

namespace DiscreteGeometry.Offsets
open Finset

theorem inward (q l u : ℝ) (hl : l ≤ q) (hu : q ≤ u) (h : u-l ≥ 2) :
    l ≤ u-2 ∧ l+2 ≤ u ∧ l ≤ q ∧ q ≤ u := by
  exact ⟨by linarith,by linarith,hl,hu⟩

theorem one_move (n t d v : ℝ) (hn : 0 < n) (ht : 0 < t)
    (hu : t ≤ 1/100) (hm : 2*t*(3/4*t*d-n*t^2) - 2*(1001/1000)*n*t^2 ≤ v)
    (hv : v ≤ 0) : 3/4*d ≤ 102/100*n := by
  by_contra! h
  have h1 : 102/100*n < 3/4*d := h
  have h2 := mul_le_mul_of_nonneg_left hu hn.le
  have hh : 0 < 3/4*d-n*t-1001/1000*n := by linarith
  have := mul_pos (sq_pos_of_pos ht) hh
  linarith

theorem overlap {ι : Type*} [Fintype ι] (a b : ι → ℝ)
    (ha : ∀ i, a i ≤ 1) (hb : ∀ i, b i ≤ 1)
    (sa : 4/7*(Fintype.card ι : ℝ) ≤ ∑ i, a i)
    (sb : 4/7*(Fintype.card ι : ℝ) ≤ ∑ i, b i) :
    (Fintype.card ι : ℝ)/7 ≤ ∑ i, min (a i) (b i) := by
  have aux : (∑ i, (a i+b i-1)) ≤ ∑ i, min (a i) (b i) :=
    sum_le_sum fun i _ => le_min (by linarith [hb i]) (by linarith [ha i])
  simp only [sum_sub_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one] at aux
  linarith

theorem diameter {ι : Type*} [Fintype ι] [Nonempty ι] (a b q : ι → ℝ) (u l : ℝ)
    (h : l ≤ u) (hl : ∀ i, l ≤ q i) (hu : ∀ i, q i ≤ u)
    (ha : ∀ i, a i ≤ 1) (hb : ∀ i, b i ≤ 1)
    (sa : 4/7*(Fintype.card ι : ℝ) ≤ ∑ i, a i)
    (sb : 4/7*(Fintype.card ι : ℝ) ≤ ∑ i, b i)
    (ca : 3/4*(∑ i, a i*(u-q i)) ≤ 102/100*(Fintype.card ι : ℝ))
    (cb : 3/4*(∑ i, b i*(q i-l)) ≤ 102/100*(Fintype.card ι : ℝ)) :
    u-l < 20 := by
  have ht := mul_le_mul_of_nonneg_right (overlap a b ha hb sa sb) (sub_nonneg.mpr h)
  rw [sum_mul] at ht
  have hs : (∑ i, min (a i) (b i)*(u-l)) ≤
      ∑ i, (a i*(u-q i)+b i*(q i-l)) := by
    apply sum_le_sum
    intro i _
    have h1 := mul_le_mul_of_nonneg_right (min_le_left (a i) (b i)) (sub_nonneg.mpr (hu i))
    have h2 := mul_le_mul_of_nonneg_right (min_le_right (a i) (b i)) (sub_nonneg.mpr (hl i))
    linarith
  rw [sum_add_distrib] at hs
  by_contra! hc
  have hn : 0 < (Fintype.card ι : ℝ) := by positivity
  have := mul_le_mul_of_nonneg_left hc hn.le
  linarith

end DiscreteGeometry.Offsets

namespace DiscreteGeometry.Offsets

/-- Strict improvement under uncrossing rules out incomparable optimizers. -/
theorem no_crossing {ι : Type*} (x y : ι → ℝ) (A B M : ℝ)
    (ha : A ≤ M) (hb : B ≤ M)
    (hs : ∀ i j, x i < y i → y j < x j → 2*M < A+B) :
    (∀ i, x i ≤ y i) ∨ (∀ i, y i ≤ x i) := by
  by_contra! h
  obtain ⟨⟨j,hj⟩,⟨i,hi⟩⟩ := h
  linarith [hs i j hi hj]

theorem translated_width {ι : Type*} (x y : ι → ℝ) (a : ι)
    (h0 : x a = y a)
    (h : (∀ i, x i ≤ y i+2) ∨ (∀ i, y i+2 ≤ x i)) :
    ∀ i, x i-y i ≤ 2 := by
  rcases h with h|h
  · intro i; linarith [h i]
  · exfalso; linarith [h a]

theorem two_labels (p q r : ℤ) (hp : p < q) (hq : q < r)
    (he : 2 ∣ q-p) (hf : 2 ∣ r-q) (hw : r-p ≤ 2) : False := by omega

theorem nested_count {ι : Type*} [Fintype ι] (lo hi x : ι → ℤ)
    (h : ∀ i, lo i ≤ x i ∧ x i ≤ hi i)
    (hw : ∀ i, hi i-lo i ≤ 1) :
    0 ≤ ∑ i, (x i-lo i) ∧
    (∑ i, (x i-lo i)) ≤ (Fintype.card ι : ℤ) := by
  constructor
  · exact Finset.sum_nonneg fun i _ => sub_nonneg.mpr (h i).1
  · have ht : (∑ i, (x i-lo i)) ≤ ∑ _i : ι, (1:ℤ) :=
      Finset.sum_le_sum fun i _ => by linarith [(h i).2, hw i]
    simpa using ht

end DiscreteGeometry.Offsets
