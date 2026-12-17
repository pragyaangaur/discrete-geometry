import DiscreteGeometry.Item20ArcMixtures
import DiscreteGeometry.Item20DoubleCuts

namespace DiscreteGeometry.SubdivisionMixtures
set_option autoImplicit false

/-- Each internal node records the two mixed sums and both chosen coefficients. -/
inductive Tree where
  | leaf
  | split (l r : Tree) (p q : ℝ) (s t : ℤ)
      (hs : -1 ≤ s ∧ s ≤ 1) (ht : -1 ≤ t ∧ t ≤ 1) (h : 0 ≤ s*t)

def value : Tree → ℝ
  | .leaf => 0
  | .split l r p q s t _ _ _ => value l + value r + ((s : ℝ)*p + (t : ℝ)*q)

def variation : Tree → ℝ
  | .leaf => 0
  | .split l r p q _ _ _ _ _ => variation l + variation r + max (max |p| |q|) |p+q|

theorem domination (a : Tree) : value a ≤ variation a := by
  induction a with
  | leaf => exact le_rfl
  | split l r p q s t hs ht h ihl ihr =>
    exact add_le_add (add_le_add ihl ihr) (DoubleCuts.mixed p q s t hs ht h)

theorem mixture {ι κ : Type} [Fintype ι] [Fintype κ]
    (w : ι → ℝ) (s : ι → κ → ℝ) (c D : κ → ℝ) (tree : ι → Tree) (M : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hp : 0 < ∑ i, w i)
    (hc : ∀ j, (∑ i, w i) * c j = ∑ i, w i * s i j)
    (he : ∀ i, ∑ j, s i j * D j = value (tree i))
    (hv : ∀ i, variation (tree i) ≤ M) :
    ∑ j, c j * D j ≤ M := by
  apply ArcMixtures.bound w s c D M hw hp hc
  intro i
  rw [he i]
  exact (domination _).trans (hv i)

theorem support {ι : Type} [Fintype ι] (w s : ι → ℝ) (z : ℝ)
    (hw : ∀ i, 0 < w i) (hs : ∀ i, |s i| ≤ 1)
    (hz : z = 1 ∨ z = -1) (h : ∑ i, w i * s i = (∑ i, w i) * z)
    (i : ι) : s i = z := by
  rcases hz with rfl | rfl
  · rw [mul_one] at h
    exact ArcMixtures.forced w s hw (fun j => (abs_le.mp (hs j)).2) h i
  · have hneg : ∑ j, w j * (-s j) = ∑ j, w j := by
      simp only [mul_neg, Finset.sum_neg_distrib, h, mul_one, neg_neg]
    have hi := ArcMixtures.forced w (fun j => -s j) hw
      (fun j => neg_le.mpr (abs_le.mp (hs j)).1) hneg i
    linarith

end DiscreteGeometry.SubdivisionMixtures
