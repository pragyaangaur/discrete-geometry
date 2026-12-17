import Mathlib

namespace DiscreteGeometry.OneSplit

theorem block (L R x y : ℝ) :
    L+R+x-y = R+(L+x-y) ∧ L+R+x-y = L+(R-y+x) := by
  constructor <;> ring

theorem physical (s h z w : ℝ) (hs : s^2=1) :
    (-s)*s*h = -h ∧ -s*h+(-s)*z-s*w= -s*(h+z+w) := by
  constructor
  · linear_combination -h*hs
  · ring

theorem terminal (h v a : ℝ)
    (hv : v ≤ a-|h|) : |h|+v ≤ a := by linarith

theorem complement (s : ℝ) (hs : s ≤ 1) (hl : 0 ≤ s) :
    s+(1-s)=1 ∧ 0 ≤ 1-s ∧ 1-s ≤ 1 := by
  constructor <;> [ring; constructor <;> linarith]

theorem sharp (F G h V B : ℝ) (hf : |F| ≤ |G|+V)
    (hg : |G| ≤ |h|) (hv : V ≤ B-|h|) : |F| ≤ B := by
  linarith

theorem gap (a b x y d : ℝ) (hx : x ≤ a) (hy : y ≤ b)
    (h : a+b ≤ x+y+d) : a-x ≤ d ∧ b-y ≤ d := by
  constructor <;> linarith

theorem splice (a b c d : ℝ) (ha : |a| ≤ b) (hc : |c| ≤ d) :
    |a+c| ≤ b+d := (abs_add_le _ _).trans (add_le_add ha hc)

theorem attaining (a b v k : ℝ) (h : k=|a+b|-|a|) (hv : |b| ≤ v) :
    k ≤ v := by linarith [abs_add_le a b]

theorem opposite (f g b e : ℝ) (hf : |f| ≤ b) (hg : |g| ≤ b)
    (h : 2*(b-e) ≤ f-g) : b-2*e ≤ f ∧ g ≤ -(b-2*e) := by
  constructor <;> linarith [(abs_le.mp hf).2,(abs_le.mp hg).1]

end DiscreteGeometry.OneSplit
