import Mathlib

/-! Quantitative reductions for the maximum hull of an odd polygon animal. -/
namespace DiscreteGeometry.OddEffective

theorem spectral_loss {A N u C : ℝ} (ha : 1/10 ≤ A) (hn : 0 < N)
    (hu : 0 ≤ u) (hc : 0 ≤ C)
    (h : A*N^2 ≤ A*(2*u)^2 + C*N) : N - 2*u ≤ 10*C := by
  by_contra! hh
  have hd : 0 < N-2*u := by linarith
  have hs : 10*C*N < (N-2*u)*N := by gcongr
  have ht : (N-2*u)*N ≤ (N-2*u)*(N+2*u) := by gcongr; linarith
  have hp : 0 ≤ N^2 - (2*u)^2 := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) hp]

theorem variation_bound {x a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (h : a*x^2 ≤ b*(1+x)) : x ≤ 1+2*b/a := by
  by_contra! hn
  have h1 : 1 < x := by linarith [div_nonneg (show 0 ≤ 2*b by positivity) ha.le]
  have h2 := (div_lt_iff₀ ha).mp (show 2*b/a < x by linarith)
  nlinarith [mul_lt_mul_of_pos_right h2 (show 0 < x by linarith),
    mul_nonneg hb (sub_nonneg.mpr h1.le)]

theorem strict_branch {s c D : ℝ} (hs : 0 ≤ s) (hu : s ≤ 31/100)
    (hc : 0 ≤ c) (he : c^2+s^2=1) (hd : D ≤ 12/100) :
    2*s*c+2*s*D+(s^2+D)+1/200 ≤ c^2 := by
  have h : 2*s*c ≤ 60/100 := by
    by_cases hh : s ≤ 30/100
    · have h1 : c ≤ 1 := by nlinarith [sq_nonneg s]
      nlinarith [mul_le_mul_of_nonneg_left h1 hs]
    · have h1 : c ≤ 96/100 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h1 hs]
  nlinarith [mul_le_mul_of_nonneg_left hd hs]

theorem interior_flat {f : ℝ → ℝ} (h : ConvexOn ℝ Set.univ f)
    {u v x M : ℝ} (hu : u < x) (hv : x < v)
    (hm : ∀ z ∈ Set.Icc u v, f z ≤ M) (hx : f x = M) :
    ∀ z ∈ Set.Icc u v, f z = M := by
  have aux : ∀ a b : ℝ, a < x → x < b → f a ≤ M → f b ≤ M → f a = M ∧ f b = M := by
    intro a b ha hb fa fb
    have hd : 0 < b-a := by linarith
    have he := h.2 (Set.mem_univ a) (Set.mem_univ b)
      (div_nonneg (sub_nonneg.mpr hb.le) hd.le)
      (div_nonneg (sub_nonneg.mpr ha.le) hd.le)
      (show (b-x)/(b-a)+(x-a)/(b-a)=1 by field_simp;ring)
    simp only [smul_eq_mul] at he
    rw [show (b-x)/(b-a)*a+(x-a)/(b-a)*b=x by field_simp;ring,hx] at he
    field_simp at he
    constructor
    · by_contra! hn
      nlinarith [mul_pos (sub_pos.mpr hb) (sub_pos.mpr (lt_of_le_of_ne fa hn)),
        mul_nonneg (sub_nonneg.mpr ha.le) (sub_nonneg.mpr fb)]
    · by_contra! hn
      nlinarith [mul_pos (sub_pos.mpr ha) (sub_pos.mpr (lt_of_le_of_ne fb hn)),
        mul_nonneg (sub_nonneg.mpr hb.le) (sub_nonneg.mpr fa)]
  intro z hz
  rcases lt_trichotomy z x with hl|hl|hl
  · exact (aux z v hl hv (hm z hz) (hm v ⟨hu.le.trans hv.le,le_rfl⟩)).1
  · exact hl.symm ▸ hx
  · exact (aux u z hu hl (hm u ⟨le_rfl,hu.le.trans hv.le⟩) (hm z hz)).2

theorem endpoint_separation {m s r : ℝ} (hm : 1 ≤ m*s)
    (hr : r < 2) :
    r < (6*(m-m/10)-2*(m+m/10))*s := by nlinarith

theorem root_cutoff {A B C T U : ℝ} (ht : 1 ≤ T) (hu : 0 ≤ U)
    (ha : 2*U < A*T) (hb : -U ≤ B) (hc : -U ≤ C) :
    0 < A*T^2+B*T+C := by
  nlinarith [mul_lt_mul_of_pos_right ha (show 0 < T by linarith),
    mul_le_mul_of_nonneg_right hb (show 0 ≤ T by linarith),
    mul_le_mul_of_nonneg_left ht hu]

theorem prefix_interaction {u t : ℝ} (hu : 0 ≤ Real.sin u) :
    0 ≤ 2*Real.sin u - Real.sin (u+t) - Real.sin (u-t) := by
  rw [Real.sin_add, Real.sin_sub]
  nlinarith [mul_nonneg hu (sub_nonneg.mpr (Real.cos_le_one t))]

theorem cut_encoding (x y c : ℝ) : -c*x*y = c*x*(1-y)-c*x := by ring

theorem bridge_switch (d h b a : ℝ) (he : b-a=h*d) (hh : 0 ≤ h) :
    (if 0 ≤ d then b else a) = max a b := by
  split
  next hd => exact (max_eq_right (by linarith [mul_nonneg hh hd])).symm
  next hd => exact (max_eq_left (by linarith [mul_nonpos_of_nonneg_of_nonpos hh (le_of_not_ge hd)])).symm

theorem deficit_gap {x a b h : ℝ} (ha : 0 < a) (hgap : 2*a*h > b^2)
    (hh : 2*b < h) :
    b*(1+x) < h+a*x^2 := by
  have h1 : 0 ≤ (2*a*x-b)^2 := sq_nonneg _
  have h2 : 0 < a*(h-2*b) := mul_pos ha (by linarith)
  apply lt_of_mul_lt_mul_left _ ha.le
  nlinarith

end DiscreteGeometry.OddEffective
