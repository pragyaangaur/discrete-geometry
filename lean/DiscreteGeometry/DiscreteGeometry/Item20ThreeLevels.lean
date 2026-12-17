import Mathlib

namespace DiscreteGeometry.ThreeLevels

set_option maxRecDepth 4096
set_option maxHeartbeats 6000000

abbrev Jet := ℤ × ℤ × ℤ × ℤ
def times (x y : Jet) : Jet :=
  let (a,b,c,d) := x
  let (e,f,g,h) := y
  (a*e,a*f+b*e,a*g+b*f+c*e,a*h+b*g+c*f+d*e)
local infixl:70 " ⋆ " => times

abbrev Vec := Fin 4 → Jet
def vertices : Fin 8 → Vec :=
  ![![(0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0)],
    ![(0, 6, -12, -2), (0, -6, 24, 2), (0, -6, 18, 2), (0, 0, 0, 0)],
    ![(6, 6, -12, -2), (0, -3, 24, 2), (0, -3, 18, 2), (0, 0, 0, 0)],
    ![(6, 12, -30, -2), (0, 3, 6, 2), (0, -9, 36, 2), (0, 0, 0, 0)],
    ![(6, 15, -30, -2), (6, 3, 6, 2), (0, -6, 36, 2), (0, 0, 0, 0)],
    ![(6, 15, -30, -2), (6, 3, 6, 2), (0, -6, 36, 2), (6, 0, 0, 0)],
    ![(6, 21, -54, -4), (6, -3, 18, 4), (0, 0, 18, 0), (6, 0, 0, 0)],
    ![(6, 24, -54, -4), (6, 0, 18, 4), (6, 0, 18, 0), (6, 0, 0, 0)]]
def det3 (x y z : Vec) (i j k : Fin 4) : Jet :=
  x i ⋆ (y j ⋆ z k - y k ⋆ z j) - x j ⋆ (y i ⋆ z k - y k ⋆ z i)
    + x k ⋆ (y i ⋆ z j - y j ⋆ z i)
def det4 (w x y z : Vec) : Jet :=
  w 0 ⋆ det3 x y z 1 2 3 - w 1 ⋆ det3 x y z 0 2 3
    + w 2 ⋆ det3 x y z 0 1 3 - w 3 ⋆ det3 x y z 0 1 2

abbrev Face := Fin 4 → Fin 8
def faces : List Face :=
  [![1,2,3,6], ![1,2,6,7], ![1,3,4,5], ![1,3,5,6], ![2,3,4,7],
   ![2,3,6,7], ![3,4,5,6], ![3,4,6,7], ![4,5,6,7]]

def side (f : Face) (j : Fin 8) : Jet :=
  let u := vertices (f 0)
  det4 (vertices (f 1) - u) (vertices (f 2) - u)
    (vertices (f 3) - u) (vertices j - u)


def lead (x : Jet) : ℤ :=
  let (a,b,c,d) := x
  if a != 0 then a else if b != 0 then b else if c != 0 then c else d

def supporting (f : Face) : Bool :=
  (List.finRange 8).all fun i =>
    ((List.finRange 4).any fun k => f k == i) ||
      decide (0 < lead (side f 0) * lead (side f i))

def orient (f : Face) : Jet :=
  let v := side f 0
  if lead v < 0 then -v else v

theorem signs : faces.all supporting = true := by decide +kernel

theorem coefficients : (faces.map orient).sum = (1296,11664,-16524,-91368) := by
  decide +kernel

theorem correction (t : ℝ) :
    3*(1-3*t)^2+2*t^2=3-18*t+29*t^2 := by ring

theorem spectral_residual (t : ℝ) :
    (1+9*t+64*t^3)^2-(1+9*t+9*t^2+t^3)*(1+9*t+64*t^3)
      + (3+3*t)*(3*t^2+3*t^3) = t^4*(576-576*t+4032*t^2) := by ring

theorem loss (x E : ℝ) (hx : 0 ≤ x) (he : x ≤ E) (h : 1 ≤ E) :
    (E-x)^3 ≤ E^3-x := by
  have hh : 1 ≤ E^2 := by nlinarith
  nlinarith [mul_nonneg hx (sub_nonneg.mpr hh),
    mul_nonneg hx (mul_nonneg (sub_nonneg.mpr he) (show 0 ≤ 2*E-x by linarith))]

theorem complete_square (x y c : ℝ) (hc : 0 < c) :
    x*y-c*x^2 ≤ y^2/(4*c) := by
  apply (le_div_iff₀ (by positivity : 0 < 4*c)).mpr
  nlinarith [sq_nonneg (2*c*x-y)]

theorem cubic_gap (t : ℝ) :
    (1+9*t-51*t^2/4-141*t^3/2) - (1+9*t-51*t^2/4-143*t^3/2) = t^3 := by
  ring

theorem growth (t E s x y : ℝ) (h : 0 < t) (he : E*t ≤ 1/4)
    (hx : s+t^3-E*t^4 ≤ x) (hy : y ≤ s+E*t^4) :
    y+t^3/2 ≤ x := by
  nlinarith [mul_le_mul_of_nonneg_right he (show 0 ≤ t^3 by positivity)]

end DiscreteGeometry.ThreeLevels
