import Mathlib

namespace DiscreteGeometry.Insertion

open Filter Topology

/-- Normal form of the two components of a three-form on five coordinates. -/
theorem extract (a b : ℝ) :
    a^2*a-a*b*b = a*(a^2-b^2) ∧ a^2*b-a*b*a=0 := by
  constructor <;> ring

theorem root_range (Y d a f : ℝ) (hd : 0 < d)
    (hh : 20*a*f ≤ d^2) (hf : 0 < a*f)
    (hr : Y^2-d*Y+a*f=0) (hu : d ≤ 2*Y) :
    9*d/10 < Y ∧ Y < d := by
  constructor
  · by_contra! h
    nlinarith [mul_nonneg (show 0 ≤ 9*d/10-Y by linarith)
      (show 0 ≤ Y-d/10 by linarith)]
  · by_contra! h
    nlinarith [mul_nonneg (show 0 ≤ Y by linarith) (show 0 ≤ Y-d by linarith)]

theorem component (Y f w A B : ℝ) (hw : 0 < w) :
    (Real.sqrt w * (Y*A-f/w*B))^2 =
      Y^2*(w*A^2) - 2*Y*f*(A*B) + f*(f/w*B^2) := by
  rw [mul_pow, Real.sq_sqrt hw.le]
  field_simp
  ring

theorem reduction (Y d a f P Q R : ℝ) (hr : Y^2-d*Y+a*f=0) :
    Y^2*P-2*Y*f*Q+f*R = Y*(d*P-2*f*Q) + f*(R-a*P) := by
  linear_combination P*hr

theorem endpoints (Y d f U V : ℝ) (lo : 9*d/10 < Y) (hi : Y < d)
    (l : 0 < 9*d*U+10*f*V) (h : 0 < 10*d*U+10*f*V) :
    0 < Y*U+f*V := by
  rcases le_total 0 U with hu|hu
  · nlinarith [mul_nonneg (sub_nonneg.mpr lo.le) hu]
  · nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hi.le) hu]

theorem strict_gap (Y d a f P Q R : ℝ) (hd : 0 < d)
    (hh : 20*a*f ≤ d^2) (hf : 0 < a*f)
    (hr : Y^2-d*Y+a*f=0) (hu : d ≤ 2*Y)
    (l : 0 < 9*d*(d*P-2*f*Q)+10*f*(R-a*P))
    (h : 0 < 10*d*(d*P-2*f*Q)+10*f*(R-a*P)) :
    0 < Y^2*P-2*Y*f*Q+f*R := by
  obtain ⟨hl,hh'⟩ := root_range Y d a f hd hh hf hr hu
  rw [reduction Y d a f P Q R hr]
  exact endpoints _ _ _ _ _ hl hh' l h

theorem square (a b c d e : ℝ) (ha : 0 ≤ a) :
    0 ≤ a^3*b^2*(c+d)^2*(c*d-b*e)^2 := by positivity

theorem compare (base scale g h volume bound : ℝ)
    (hs : 0 ≤ scale) (loss : volume ≤ base + scale*g)
    (arc : base + scale*h ≤ bound) (better : g ≤ h) : volume ≤ bound := by
  exact loss.trans ((add_le_add_right (mul_le_mul_of_nonneg_left better hs) _).trans arc)

/-- The perturbing length can tend to zero at any rate. -/
theorem eventually_bounded {ι : Type*} {l : Filter ι}
    (base scale g h volume bound : ι → ℝ) (G H : ℝ)
    (hg : Tendsto g l (𝓝 G)) (hh : Tendsto h l (𝓝 H)) (gap : G < H)
    (hs : ∀ᶠ i in l, 0 ≤ scale i)
    (loss : ∀ᶠ i in l, volume i ≤ base i + scale i*g i)
    (arc : ∀ᶠ i in l, base i + scale i*h i ≤ bound i) :
    ∀ᶠ i in l, volume i ≤ bound i := by
  filter_upwards [hs, loss, arc, hg.eventually_lt hh gap] with i hi hj hk hl
  exact compare _ _ _ _ _ _ hi hj hk hl.le

end DiscreteGeometry.Insertion
