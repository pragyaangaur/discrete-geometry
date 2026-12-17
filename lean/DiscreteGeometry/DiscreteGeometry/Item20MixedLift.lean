import Mathlib

namespace DiscreteGeometry.MixedLift

abbrev V := ℤ × ℤ × ℤ

def difference (p q : V) : V := (p.1-q.1,p.2.1-q.2.1,p.2.2-q.2.2)
def det (x y z : V) : ℤ :=
  let (a,b,c) := x
  let (d,e,f) := y
  let (g,h,i) := z
  a*(e*i-f*h)+b*(f*g-d*i)+c*(d*h-e*g)

def steps : List V :=
  [ (454756, 593683, 663880),
    (-350245, 751762, 558732),
    (-105686, 904910, -412271),
    (-722571, 379448, -577848),
    (488966, 209429, -846788),
    (947711, 275116, -161724) ]

def points : List V :=
  [ (0, 0, 0),
    (454756, 593683, 663880),
    (104511, 1345445, 1222612),
    (0, 0, 0),
    (-105686, 904910, -412271),
    (-828257, 1284358, -990119),
    (0, 0, 0),
    (488966, 209429, -846788),
    (1436677, 484545, -1008512) ]

def bounded (p : V) : Bool :=
  let (a,b,c) := p
  decide (0 < a*a+b*b+c*c ∧ a*a+b*b+c*c ≤ 10^12)

def faces : List (List ℕ) :=
  [[1, 2, 3, 4, 8], [1, 2, 3, 6, 8], [1, 2, 4, 5, 8], [2, 3, 4, 5, 6], [2, 3, 4, 6, 8], [2, 4, 5, 6, 8], [2, 5, 6, 7, 8], [4, 5, 6, 8], [5, 6, 7, 8]]

def rel (face : List ℕ) (j : ℕ) : V :=
  let anchor := (face.find? (fun k => k/3 == j/3)).getD 9
  difference points[j]! points[anchor]!

def value (face : List ℕ) (j : ℕ) : ℤ :=
  let edges := (face.map (rel face)).filter (fun x => x != (0,0,0))
  det edges[0]! edges[1]! (rel face j)

def apex (face : List ℕ) : ℕ := if face.length = 5 then 0 else 3

def supports (face : List ℕ) : Bool :=
  let a := apex face
  (List.range 9).all (fun j => decide (j < a) ||
    face.contains j || decide (0 < value face a * value face j))

def volume : ℕ := (faces.map (fun f => (value f (apex f)).natAbs)).sum

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

theorem short : steps.all bounded = true := by decide +kernel

theorem cumulative : ∀ i : Fin 6,
    difference points[1+i.val+i.val/2]! points[i.val+i.val/2]! = steps[i.val]! := by
  decide +kernel

theorem supporting : faces.all supports = true := by decide +kernel

theorem exact : volume = 12053945920877952994 := by decide +kernel

theorem strict : 5570*10^13*6^3 < volume := by decide +kernel

theorem allowance : (1:ℝ)/18^2 + 540/(539*27*108*24) < (557/10000)^2 := by norm_num

theorem positive_cubic (a b c d x : ℝ) (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (hx : 0 ≤ x) : 0 < a+b*x+c*x^2+d*x^3 := by positivity

theorem expansion (x n : ℝ) :
    (n+24*x)^3 = n^3+72*n^2*x+1728*n*x^2+13824*x^3 := by ring

theorem split (n : ℕ) :
    n/3+(n+1)/3+(n+2)/3=n := by omega

theorem repeat_counts (r j : ℕ) (hr : r ≤ 8) :
    (2*(j+1)*r+8)/16 - (2*j*r+8)/16 ≤ 1 := by
  have h : 2*(j+1)*r=2*j*r+2*r := by ring
  omega

end DiscreteGeometry.MixedLift
