import Mathlib

namespace DiscreteGeometry.Reattachment
set_option autoImplicit false

theorem height_bound (L a d : ℝ) (ha : 0 ≤ a) (hd : 0 ≤ d)
    (h : a ≤ L * Real.sqrt (d * a)) (hl : 0 < L) :
    a ≤ L^2 * d := by
  rcases ha.eq_or_lt with h0|hp
  · rw [← h0]
    positivity
  have hs := pow_le_pow_left₀ ha h 2
  rw [mul_pow, Real.sq_sqrt (mul_nonneg hd ha)] at hs
  apply le_of_mul_le_mul_right _ hp
  nlinarith only [hs]

theorem planar (b r t₁ t₂ v₁ v₂ k x : ℝ) (hb : 0 < b)
    (hk : k = t₁*v₁+t₂*v₂) (hx : x = t₁^2+t₂^2)
    (h : 1+(-2*t₁*v₁+r*v₁^2)/b ≤ 1+(2*t₂*v₂+t₂^2)/b) :
    t₁^2 + r*v₁^2 ≤ 2*k+x := by
  have h' := (div_le_div_iff_of_pos_right hb).mp (le_of_add_le_add_left h)
  linarith

theorem det_expansion (a b c d s r : ℝ) :
    (s-a^2-r*c^2)*(s-b^2-r*d^2) - (a*b+r*c*d)^2 =
    s^2-s*((a^2+b^2)+r*(c^2+d^2))+
    r*((a^2+b^2)*(c^2+d^2)-(a*c+b*d)^2) := by
  ring

theorem determinant (x y k r : ℝ) (hk : 0 ≤ k)
    (hz : k = 0 → r*y ≤ x)
    (h : 0 ≤ (2*k+x)^2-(2*k+x)*(x+r*y)+r*(x*y-k^2)) :
    r*(2*y+k) ≤ 2*x+4*k := by
  rcases hk.eq_or_lt with he|hp
  · have := hz he.symm
    rw [← he]
    linarith
  apply le_of_mul_le_mul_left _ hp
  nlinarith only [h]

theorem incident (L a b x y k : ℝ) (hl : 0 < L) (ha : 0 < a) (hb : 0 < b)
    (h : a/b*(2*y+k) ≤ 2*x+4*k) :
    0 ≤ 2*(L*x/a-L*y/b)+4*(L*k/a)-L*k/b := by
  have hs := mul_le_mul_of_nonneg_left h (show 0 ≤ L/a by positivity)
  field_simp at hs ⊢
  rw [mul_zero]
  apply mul_nonneg hl.le
  linarith

theorem exchange (a b A B C D : ℝ) (hab : b < a)
    (h : b*(A+C)^2+a*(B+D)^2 ≤ a*(A+C)^2+b*(B+D)^2)
    (hp : 0 < A+C) (hq : 0 < B+D) (ho : C ≤ D) :
    (C-D)^2 ≤ (A-B)^2 := by
  have hs : (B+D)^2 ≤ (A+C)^2 := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hab)
    linarith
  have ht : B+D ≤ A+C := by
    by_contra! hh
    nlinarith only [hs, mul_pos (sub_pos.mpr hh) (add_pos hp hq)]
  have hn : 0 ≤ D-C := sub_nonneg.mpr ho
  nlinarith only [sq_le_sq₀ hn (show 0 ≤ A-B by linarith) |>.mpr
    (show D-C ≤ A-B by linarith)]

theorem psd_det (a b c : ℝ)
    (h : ∀ x y : ℝ, 0 ≤ a*x^2+2*b*x*y+c*y^2) :
    0 ≤ a*c-b^2 := by
  have ha : 0 ≤ a := by simpa using h 1 0
  have hc : 0 ≤ c := by simpa using h 0 1
  rcases ha.eq_or_lt with he|hp
  · rcases hc.eq_or_lt with hf|hq
    · rw [← he, ← hf] at h ⊢
      nlinarith [h 1 1, h 1 (-1)]
    apply nonneg_of_mul_nonneg_left _ hq
    nlinarith only [h c (-b)]
  apply nonneg_of_mul_nonneg_left _ hp
  nlinarith only [h (-b) a]


/-- The unnormalized planar inequality forces the attachment bound,
including orthogonal steps. -/
theorem attachment (a b c d r : ℝ)
    (hk : 0 ≤ a*c+b*d) (hy : 0 < c^2+d^2)
    (h : ∀ u v : ℝ, (u*a+v*b)^2+r*(u*c+v*d)^2 ≤
      (2*(a*c+b*d)+(a^2+b^2))*(u^2+v^2)) :
    r*(2*(c^2+d^2)+(a*c+b*d)) ≤ 2*(a^2+b^2)+4*(a*c+b*d) := by
  apply determinant _ _ _ _ hk
  · intro hz
    have hcd := h c d
    rw [show c*a+d*b = 0 by linarith, hz] at hcd
    apply le_of_mul_le_mul_right _ hy
    nlinarith only [hcd]
  · let s := 2*(a*c+b*d)+(a^2+b^2)
    rw [← det_expansion]
    have hm := psd_det (s-a^2-r*c^2) (-(a*b+r*c*d)) (s-b^2-r*d^2) (by
      intro u v
      dsimp [s]
      nlinarith only [h u v])
    rw [neg_sq] at hm
    exact hm

theorem slope_sum {ι : Type} [Fintype ι] (w f σ : ι → ℝ) (z L : ℝ)
    (h : ∑ i, w i * f i ^ 2 = L^2) :
    ∑ i, w i * (f i - σ i * z)^2 =
      L^2 - 2*z*(∑ i, w i * σ i * f i) + z^2*(∑ i, w i * σ i ^ 2) := by
  rw [← h, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring


theorem elementary (t b c d e : ℝ) :
    t/2*((1-b+d)*(t-3*c+5*e)-(t-c+e)*(-2*b+4*d)+(1-b+d)*(t-c+e))
      -(t-c+e)^2 =
    t*b*c-t^2*d-c^2+t*e-2*e*(t*b-c)+e*(t*d-e) := by
  ring

theorem first_square (a b c d e : ℝ) (ha : 0 ≤ a) (he : 0 ≤ e) :
    2*(a^3*b^2*c*d*e) ≤ 2*(a^3*b^2*e)+(a^3*b^2*c^2*d^2*e)/2 := by
  have h : 0 ≤ a^3*b^2*e*(c*d-2)^2 := by positivity
  nlinarith only [h]

theorem second_square (a b c d e : ℝ) (ha : 0 ≤ a) (he : 0 ≤ e) :
    4*(a^2*b^2*c^2*d*e) ≤ 4*(a*b^2*c^2*e)+a^3*b^2*c^2*d^2*e := by
  have h : 0 ≤ a*b^2*c^2*e*(a*d-2)^2 := by positivity
  nlinarith only [h]

theorem order_bounds (a b x y D : ℝ) (hab : b < a) (hb : 0 < b)
    (ht : b*x < a*y) (hu : b*(1-y) < a*(1-x))
    (hx : (a-b)*D ≤ a*(x-y)) :
    D < x ∧ D < 1-y ∧ b*D < a*y ∧ b*D < a*(1-x) := by
  have h₁ : D < x := by
    apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr hab.le)
    linarith
  have h₂ : D < 1-y := by
    apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr hab.le)
    linarith
  exact ⟨h₁,h₂,lt_trans (mul_lt_mul_of_pos_left h₁ hb) ht,
    lt_trans (mul_lt_mul_of_pos_left h₂ hb) hu⟩


/-- Outgoing gradients give a column dominant matrix at an extreme label. -/
theorem extreme_degree {ι : Type} [Fintype ι] [DecidableEq ι]
    (F : Matrix ι (Fin 3) ℝ) (V : Matrix (Fin 3) ι ℝ)
    (hoff : ∀ i j, i ≠ j → (F * V) i j ≤ 0)
    (hcol : ∀ j, 0 < ∑ i, (F * V) i j) :
    Fintype.card ι ≤ 3 := by
  let M := F * V
  have hdet : M.det ≠ 0 := by
    apply det_ne_zero_of_sum_col_lt_diag
    intro j
    have he : ∑ i ∈ Finset.univ.erase j, ‖M i j‖ =
        -∑ i ∈ Finset.univ.erase j, M i j := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Real.norm_eq_abs, abs_of_nonpos (hoff i j (Finset.mem_erase.mp hi).1)]
    rw [he, Real.norm_eq_abs]
    have hc : 0 < ∑ i, M i j := hcol j
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)] at hc
    exact lt_of_lt_of_le (by linarith) (le_abs_self (M j j))
  rw [← Matrix.rank_of_det_ne_zero hdet]
  exact (Matrix.rank_mul_le_left F V).trans
    (F.rank_le_card_width.trans (Fintype.card_fin 3).le)

end DiscreteGeometry.Reattachment
