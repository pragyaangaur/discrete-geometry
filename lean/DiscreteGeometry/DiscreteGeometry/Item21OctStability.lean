import Mathlib
namespace DiscreteGeometry.OctStability

def cap (a x : ℝ) := min 1 (a-x)

theorem cap_mono (a x y : ℝ) (h : x ≤ y) : cap a y ≤ cap a x :=
  min_le_min le_rfl (by linarith)

theorem cap_strict (a x y : ℝ) (hy : a-1 < y) (h : x < y) :
    cap a y < cap a x := by
  unfold cap
  rw [min_eq_right (by linarith : a-y ≤ 1)]
  exact lt_min (by linarith) (by linarith)

theorem clearance (a u v : ℝ) (ha : a < 1.5)
    (hh : cap a u + cap a v ≤ cap a (1-u)+cap a (1-v)) : 1 ≤ u+v := by
  by_contra! he
  have h1 := cap_mono a u (1-v) (by linarith)
  have h2 := cap_mono a v (1-u) (by linarith)
  rcases le_total u v with h|h
  · linarith [cap_strict a v (1-u) (by linarith) (by linarith)]
  · linarith [cap_strict a u (1-v) (by linarith) (by linarith)]

theorem scaled (a R u : ℝ) (ha : 1 < a) (hr : R < 1) :
    min R ((a-1)*R+u) < cap a (1-u) := by
  apply lt_min
  · exact lt_of_le_of_lt (min_le_left _ _) hr
  · apply lt_of_le_of_lt (min_le_right _ _)
    nlinarith

theorem contact (u v y w h : ℝ) (hu : u+v=1) (hy : cap (Real.sqrt 2) u ≤ y)
    (hw : cap (Real.sqrt 2) v ≤ w) (h1 : h+y ≤ cap (Real.sqrt 2) (1-u))
    (h2 : w-h ≤ cap (Real.sqrt 2) (1-v)) :
    h+y-w=0 := by
  rw [show 1-u=v by linarith] at h1
  rw [show 1-v=u by linarith] at h2
  linarith

theorem projection (x h l : ℝ) (hx : 0 ≤ x) (hh : 0 ≤ h)
    (hl : 0 ≤ l) (hs : 2 ≤ l^2) (ha : h*l ≤ 0.915)
    (he : 1 ≤ x^2+h^2) : 0.75 < x := by
  have h1 : 1.4 < l := by nlinarith
  have h2 : h ≤ 0.66 := by nlinarith
  nlinarith

theorem empty (p m x y : ℝ) (hp : p ≤ 1.09) (hm : m ≤ 0.55)
    (hx : 0.75 < x) (hy : y ≤ p-x+m) : y < 1 := by linarith

theorem double (r a y : ℝ) (ha : 1.414 < a)
    (hy : a-0.5+|r| ≤ y) : 0.914 < y := by linarith [abs_nonneg r]

theorem stagger (x y a : ℝ)
    (h1 : a-x ≤ y) (h2 : a-(1-x) ≤ y) : |x-0.5| ≤ y-(a-0.5) := by
  rw [abs_le]; constructor <;> linarith

theorem counting (n b g t : ℕ) (he : 2*n ≤ t+b)
    (hl : t ≤ g+3*b) : 2*n ≤ g+4*b := by omega

end DiscreteGeometry.OctStability
