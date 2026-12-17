import Mathlib

namespace DiscreteGeometry.TailSix

/-- The endpoint certificate can use an interpolated upper bound on the
square root of the discriminant, even if the signed factor is negative. -/
theorem endpoint (d b t c X L U : ℝ) (ht : 0 < t) (hL : t ≤ L)
    (hpos : 0 ≤ t^2 + X*c)
    (hcert : L*(2*U-d-X*b) ≤ t^2 + X*c) :
    U ≤ (d+t)/2 + X*((b+c/t)/2) := by
  have h : t*(2*U-d-X*b) ≤ t^2 + X*c := by
    rcases le_total (2*U-d-X*b) 0 with h|h
    · exact (mul_nonpos_of_nonneg_of_nonpos ht.le h).trans hpos
    · exact (mul_le_mul_of_nonneg_right hL h).trans hcert
  field_simp
  linarith

theorem chord (A : ℝ → ℝ) (X x y s : ℝ) (hX : 0 < X)
    (hx : 0 ≤ x) (hxX : x ≤ X)
    (hc : ConvexOn ℝ (Set.Icc 0 X) A)
    (h0 : A 0 ≤ y) (h1 : A X ≤ y+X*s) :
    A x ≤ y+x*s := by
  have h : x/X ≤ 1 := (div_le_iff₀ hX).mpr (by linarith)
  have p : 0 ≤ x/X := div_nonneg hx hX.le
  have a := hc.2 (show (0:ℝ) ∈ Set.Icc 0 X from ⟨le_rfl,hX.le⟩)
    (show X ∈ Set.Icc 0 X from ⟨hX.le,le_rfl⟩)
    (sub_nonneg.mpr h) p (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, div_mul_cancel₀ _ hX.ne'] at a
  refine a.trans ?_
  calc
    _ ≤ (1-x/X)*y + x/X*(y+X*s) :=
      add_le_add (mul_le_mul_of_nonneg_left h0 (by linarith))
        (mul_le_mul_of_nonneg_left h1 p)
    _ = _ := by field_simp; ring

/-- A differentiable convex comparison, in the form of its one-sided
supporting inequality, suffices at the singular end. -/
theorem tail (A Y : ℝ → ℝ) (d b t c X L U : ℝ)
    (ht : 0 < t) (hL : t ≤ L) (hX : 0 < X)
    (hpos : 0 ≤ t^2+X*c) (hcert : L*(2*U-d-X*b) ≤ t^2+X*c)
    (hc : ConvexOn ℝ (Set.Icc 0 X) A)
    (h0 : A 0 ≤ (d+t)/2) (h1 : A X ≤ U)
    (hs : ∀ x ∈ Set.Icc 0 X, (d+t)/2 + x*((b+c/t)/2) ≤ Y x) :
    ∀ x ∈ Set.Icc 0 X, A x ≤ Y x := by
  intro x hx
  exact (chord A X x _ _ hX hx.1 hx.2 hc h0
    (h1.trans (endpoint d b t c X L U ht hL hpos hcert))).trans (hs x hx)

theorem crossover (x : ℝ) (hx : 0 < x) :
    x ≤ 1/20 ∨ x ∈ Set.Icc (1/20:ℝ) (1/5) ∨
    x ∈ Set.Icc (1/5:ℝ) 6 ∨ (6/5:ℝ)/x ≤ 1/5 := by
  rw [div_le_iff₀ hx]
  simp only [Set.mem_Icc]
  by_cases h : x ≤ 1/20
  · exact Or.inl h
  by_cases a : x ≤ 1/5
  · exact Or.inr (Or.inl ⟨by linarith,a⟩)
  by_cases b : x ≤ 6
  · exact Or.inr (Or.inr (Or.inl ⟨by linarith,b⟩))
  · exact Or.inr (Or.inr (Or.inr (by linarith)))

theorem short_sixth (r m q : ℝ) (hr : 36/25 ≤ r) (hm : 2 ≤ m)
    (hq : 1 ≤ 2*q*(m+r)) :
    131/100*(q+1/(m+1)) < r*(q+1/(m+r)) := by
  have hp : 0 < m+1 := by linarith
  have ht : 0 < m+r := by linarith
  have a : 131/100*(3*m+1+2*r) < 3*r*(m+1) := by
    nlinarith [mul_nonneg (show 0 ≤ m-2 by linarith) (show 0 ≤ r-36/25 by linarith)]
  have u := mul_nonneg (show 0 ≤ 2*q*(m+r)-1 by linarith)
    (mul_nonneg (show 0 ≤ r-131/100 by linarith) hp.le)
  field_simp
  linarith

theorem long_sixth (r m q : ℝ) (hr : 36/25 ≤ r) (hm : 4 ≤ m)
    (hq : 0 ≤ q) :
    131/100*(q+1/(m+1)) < r*(q+1/(m+r)) := by
  have hp : 0 < m+1 := by linarith
  have ht : 0 < m+r := by linarith
  rw [mul_add, mul_add]
  exact add_lt_add_of_le_of_lt (show 131/100*q ≤ r*q from mul_le_mul_of_nonneg_right
    (by linarith) hq) (show 131/100*(1/(m+1)) < r*(1/(m+r)) by
      field_simp
      nlinarith [mul_nonneg (show 0 ≤ m-4 by linarith) (show 0 ≤ r-36/25 by linarith)])


noncomputable def root (a b d e f x : ℝ) : ℝ :=
  (d+x*b + Real.sqrt ((d+x*b)^2-4*(a+x)*(f+x*e)))/2

theorem derivative (a b d e f : ℝ) (h : 0 < d^2-4*a*f) :
    HasDerivAt (root a b d e f)
      ((b+(d*b-2*(f+a*e))/Real.sqrt (d^2-4*a*f))/2) 0 := by
  have u := hasDerivAt_id' (0:ℝ)
  have v := (u.mul_const b).const_add d
  have w := ((v.pow 2).sub (((u.const_add a).const_mul 4).mul
    ((u.mul_const e).const_add f)))
  have q := w.sqrt (by simp only [Pi.sub_apply, Pi.pow_apply, Pi.mul_apply, zero_mul, add_zero]; exact h.ne')
  have z := (v.add q).div_const 2
  simp only [Pi.sub_apply, Pi.pow_apply, Pi.mul_apply, zero_mul, add_zero, one_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one] at z
  convert z using 1
  all_goals first | rfl | (field_simp; ring)

theorem support (Y : ℝ → ℝ) (X s : ℝ) (hX : 0 < X)
    (hc : ConvexOn ℝ (Set.Icc 0 X) Y) (hd : HasDerivAt Y s 0) :
    ∀ x ∈ Set.Icc 0 X, Y 0 + x*s ≤ Y x := by
  intro x hx
  rcases hx.1.eq_or_lt with h|h
  · simp [← h]
  have b := hc.le_slope_of_hasDerivAt (show (0:ℝ) ∈ Set.Icc 0 X from
    ⟨le_rfl,hX.le⟩) hx h hd
  rw [slope_def_field, sub_zero, le_div_iff₀ h] at b
  linarith

theorem comparison (A : ℝ → ℝ) (a b d e f X L U : ℝ)
    (h : 0 < d^2-4*a*f) (hX : 0 < X)
    (hL : Real.sqrt (d^2-4*a*f) ≤ L)
    (hpos : 0 ≤ d^2-4*a*f+X*(d*b-2*(f+a*e)))
    (hcert : L*(2*U-d-X*b) ≤ d^2-4*a*f+X*(d*b-2*(f+a*e)))
    (hc : ConvexOn ℝ (Set.Icc 0 X) A)
    (hy : ConvexOn ℝ (Set.Icc 0 X) (root a b d e f))
    (h0 : A 0 ≤ root a b d e f 0) (h1 : A X ≤ U) :
    ∀ x ∈ Set.Icc 0 X, A x ≤ root a b d e f x := by
  have hs := support _ X _ hX hy (derivative a b d e f h)
  have zero : root a b d e f 0 = (d+Real.sqrt (d^2-4*a*f))/2 := by simp [root]
  rw [zero] at hs h0
  exact tail A _ d b _ (d*b-2*(f+a*e)) X L U (Real.sqrt_pos.mpr h) hL hX
    (by rw [Real.sq_sqrt h.le]; exact hpos)
    (by rw [Real.sq_sqrt h.le]; exact hcert) hc h0 h1 hs

end DiscreteGeometry.TailSix
