import Mathlib

namespace DiscreteGeometry.DoubleCuts
set_option autoImplicit false

def bracket (a b c : Fin 3 → ℝ) : ℝ :=
  a 0 * (b 1*c 2-b 2*c 1) + a 1 * (b 2*c 0-b 0*c 2) + a 2 * (b 0*c 1-b 1*c 0)

theorem plucker (a b c d e f : Fin 3 → ℝ) :
    bracket a b c * bracket d e f - bracket a b d * bracket c e f +
    bracket a b e * bracket c d f - bracket a b f * bracket c d e = 0 := by
  unfold bracket
  ring

theorem cut_normal (s t u : ℝ) (hu : u ≠ 0) (hs : (s-t)*u=0) : s=t :=
  sub_eq_zero.mp ((mul_eq_zero.mp hs).resolve_right hu)

theorem switch_contradiction (x y z : ℝ) (hx : 0 < x) (hy : y ≠ z)
    (h : (y-z)*x=0) : False :=
  hy (cut_normal y z x hx.ne' h)

theorem split (a b : ℝ) (h : 0 ≤ a*b) :
    (0 ≤ a ∧ 0 ≤ b) ∨ (a ≤ 0 ∧ b ≤ 0) := by
  rcases le_total 0 a with ha|ha <;> rcases le_total 0 b with hb|hb
  · exact Or.inl ⟨ha,hb⟩
  · by_cases h0 : a=0
    · exact Or.inr ⟨h0.le,hb⟩
    · exact Or.inl ⟨ha,nonneg_of_mul_nonneg_right h (lt_of_le_of_ne ha (Ne.symm h0))⟩
  · by_cases h0 : b=0
    · exact Or.inr ⟨ha,h0.le⟩
    · exact Or.inl ⟨nonneg_of_mul_nonneg_left h (lt_of_le_of_ne hb (Ne.symm h0)),hb⟩
  · exact Or.inr ⟨ha,hb⟩

theorem mixed (p q : ℝ) (s t : ℤ) (hs : -1 ≤ s ∧ s ≤ 1)
    (ht : -1 ≤ t ∧ t ≤ 1) (h : 0 ≤ s*t) :
    (s : ℝ)*p + (t : ℝ)*q ≤ max (max |p| |q|) |p+q| := by
  have a := le_max_left (max |p| |q|) |p+q|
  have b := le_max_right (max |p| |q|) |p+q|
  have c := (le_max_left |p| |q|).trans a
  have d := (le_max_right |p| |q|).trans a
  obtain ⟨hs1,hs2⟩ := hs
  obtain ⟨ht1,ht2⟩ := ht
  generalize max (max |p| |q|) |p+q| = r at a b c d ⊢
  interval_cases s <;> interval_cases t <;> norm_num at h <;> norm_num <;>
    linarith [le_abs_self p,le_abs_self q,le_abs_self (p+q),
      neg_le_abs p,neg_le_abs q,neg_le_abs (p+q)]

theorem certificate {n : ℕ} (r w : Fin n → ℝ)
    (h : ∀ i, 0 ≤ w i * r i) (i : Fin n) (hw : 0 < w i) (hr : 0 < r i)
    (zero : ∑ j, w j * r j = 0) : False := by
  have p := Finset.sum_pos' (s := Finset.univ) (f := fun j => w j * r j)
    (fun j _ => h j) ⟨i, Finset.mem_univ _, mul_pos hw hr⟩
  exact (ne_of_gt p) zero

end DiscreteGeometry.DoubleCuts
