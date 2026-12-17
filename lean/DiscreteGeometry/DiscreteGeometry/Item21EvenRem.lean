import Mathlib

namespace DiscreteGeometry.EvenRem

theorem scaled_cap (r u c s : ℝ) (hr : 0 < r) (h : r < 1)
    (hc : c < 1) (hs : 0 < s) :
    r*((1-(1-u/r)*c)/s) < (1-(1-u)*c)/s := by
  rw [← mul_div_assoc, div_lt_div_iff_of_pos_right hs]
  field_simp
  nlinarith [mul_pos hr (mul_pos (sub_pos.mpr h) (sub_pos.mpr hc))]

theorem monotone_gap (f : ℝ → ℝ) (hm : AntitoneOn f (Set.Icc 0 1))
    (hd : ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1,
      x < y → 1/2 < y → f y < f x)
    (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (h : u+v < 1) :
    f (1-u)+f (1-v) < f u + f v := by
  have U : u ∈ Set.Icc (0:ℝ) 1 := by constructor <;> linarith
  have V : v ∈ Set.Icc (0:ℝ) 1 := by constructor <;> linarith
  have A : 1-u ∈ Set.Icc (0:ℝ) 1 := by constructor <;> linarith
  have B : 1-v ∈ Set.Icc (0:ℝ) 1 := by constructor <;> linarith
  rcases lt_or_ge u (1/2) with ha|ha
  · linarith [hd v V _ A (by linarith) (by linarith), hm U B (by linarith)]
  · linarith [hd u U _ B (by linarith) (by linarith), hm V A (by linarith)]

theorem two_edges (s c : ℝ) (ht : s^2+c^2=1)
    (hs : 0 < s) (hc : 0 < c) (hl : c < 1/2) : (1-c/2)/s < s := by
  rw [div_lt_iff₀ hs]
  nlinarith

theorem stagger (s c x v : ℝ) (hs : 0 < s)
    (hy : (1-(1/2-|x|)*c)/s ≤ (1-c/2)/s+v) : c*|x| ≤ s*v := by
  rw [div_le_iff₀ hs, add_mul, div_mul_cancel₀ _ hs.ne'] at hy
  linarith

theorem projection (s c x v : ℝ) (ht : s^2+c^2=1)
    (hc : 0 < c) (hv : 0 < v) (hx : c*|x| ≤ s*v) :
    c/2 ≤ v/(2*Real.sqrt (x^2+v^2)) := by
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ c*|x|) hx 2
  rw [mul_pow, sq_abs, mul_pow] at hsq
  have h1 : (c*Real.sqrt (x^2+v^2))^2 ≤ v^2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith [congrArg (fun z : ℝ => z*v^2) ht]
  rw [le_div_iff₀ (by positivity : 0 < 2*Real.sqrt (x^2+v^2))]
  nlinarith [show 0 ≤ c*Real.sqrt (x^2+v^2) by positivity]

theorem merge {ι E : Type*} [AddCommGroup E] (S : Finset ι)
    (good : ι → Prop) [DecidablePred good] (q : ι → E)
    (hz : ∀ i ∈ S, good i → q i = 0) :
    ∑ i ∈ S, q i = ∑ i ∈ S.filter (fun i => ¬good i), q i := by
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro i hi hn
  exact hz i hi (by by_contra h; exact hn (Finset.mem_filter.mpr ⟨hi,h⟩))

theorem norm_cost (d : ℕ) (x m : ℝ) (hx : 0 < x) (hm : 0 ≤ m)
    (hn : 1 ≤ (1/x^(d+1))*m^(d+1)) : x ≤ m := by
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity), one_mul] at hn
  by_contra! h
  exact (not_lt.mpr hn) (pow_lt_pow_left₀ h hm (by omega))

theorem charge_count {ι : Type*} (S : Finset ι) (m : ι → ℝ) (x T : ℝ)
    (hm : ∀ i ∈ S, x ≤ m i) (hb : ∑ i ∈ S, m i ≤ T) : S.card*x ≤ T := by
  simpa using (Finset.sum_le_sum hm).trans hb

theorem optimize (a : ℕ) (T x n C b r : ℝ)
    (hx : 1 ≤ x) (ht : T = x^(a+2)) (hc : 0 ≤ C)
    (hb : b*x ≤ T) (hr : r ≤ T*x^(a+1)) (hn : n ≤ C*(T+T*b+r)) :
    n ≤ 3*C*x^(2*a+3) := by
  have hxp : 0 < x := by linarith
  have hp : 1 ≤ x^(a+1) := one_le_pow₀ hx
  have hh : b ≤ x^(a+1) := by
    rw [ht, pow_succ] at hb
    exact le_of_mul_le_mul_right hb hxp
  have hT : 0 ≤ T := by rw [ht]; positivity
  have h0 : T*x^(a+1) = x^(2*a+3) := by
    rw [ht, ← pow_add]; ring_nf
  have h1 : T+T*b+r ≤ 3*x^(2*a+3) := by
    nlinarith [mul_le_mul_of_nonneg_left hh hT, mul_le_mul_of_nonneg_left hp hT]
  nlinarith [mul_le_mul_of_nonneg_left h1 hc]

end DiscreteGeometry.EvenRem
