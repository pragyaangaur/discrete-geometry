import Mathlib

namespace DiscreteGeometry.SmallGale

abbrev V := ℤ × ℤ × ℤ

def difference (p q : V) : V := (p.1-q.1,p.2.1-q.2.1,p.2.2-q.2.2)
def det (x y z : V) : ℤ :=
  let (a,b,c) := x
  let (d,e,f) := y
  let (g,h,i) := z
  a*(e*i-f*h)+b*(f*g-d*i)+c*(d*h-e*g)

def rows : List V :=
  [ (7, 2, 2),
    (-4, -6, -2),
    (-1, 8, 2),
    (5, -6, -3),
    (-8, 3, 4),
    (8, 2, -6),
    (-4, -6, 6),
    (-1, 8, -6),
    (5, -5, 5),
    (-4, 1, -6),
    (-1, 1, 8) ]

def scales : List ℕ := [8601, 8543, 8485, 8679, 8442, 8262, 8594, 8312, 8578, 8744, 8563]


def smul (c : ℤ) (v : V) : V := (c*v.1,c*v.2.1,c*v.2.2)
def outer (i : V → ℤ) (l : List V) : V :=
  ((l.map (fun v => i v*v.1)).sum,(l.map (fun v => i v*v.2.1)).sum,
   (l.map (fun v => i v*v.2.2)).sum)

def gramDet (l : List V) : ℤ :=
  det (outer (fun v => v.1) l) (outer (fun v => v.2.1) l) (outer (fun v => v.2.2) l)

def permitted (i : ℕ) : Bool :=
  let t := gramDet (rows.eraseIdx i)
  decide (0 < t ∧ 10000^2*t ≤ gramDet rows * (scales[i]! : ℤ)^2)

def scaled := (rows.zip scales).map (fun v => smul v.2 v.1)
def changes := List.zipWith difference (scaled ++ [(0,0,0)]) ((0,0,0)::scaled)
def area (x y : V) := x.1*y.2.1-x.2.1*y.1

def cone (x y z : V) : ℕ :=
  let d := det x y z
  if 0 < d*area x y ∧ 0 < d*area y z ∧ 0 < d*area z x then d.natAbs else 0

def third (x y : V) : List V → ℕ
  | [] => 0
  | z::zs => cone x y z + third x y zs

def second (x : V) : List V → ℕ
  | [] => 0
  | y::ys => third x y ys + second x ys

def triples : List V → ℕ
  | [] => 0
  | x::xs => second x xs + triples xs

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

theorem gram : gramDet rows = 19095362 := by decide +kernel

theorem divisions : (List.range 11).all permitted = true := by decide +kernel

theorem sum : triples changes = 30605677915439624 := by decide +kernel

theorem comparison :
    19095362*scales.prod^2*11^9*(3*(100000*11)^2-314159^2)^2 <
    (triples changes)^2*10000^16*8^8*(3*314159*100000*11)^2 := by
  rw [sum]
  decide +kernel

theorem diagonal (t : ℝ) :
    1-3*t ≤ (1-t)^2-(t-t^2) := by nlinarith [sq_nonneg t]

theorem correction : (3:ℝ)*(17/5-3)/57/(4/5)=1/38 := by norm_num

theorem margin : (1:ℝ) < (1-3/380)*1009/1000 := by norm_num

theorem odd (n : ℕ) (h : 57 ≤ n) (hp : n%2=1) :
    ∃ x r : ℕ, r<19 ∧ n=19*(3+2*x)+2*r := by
  exact ⟨(n-57)/38,((n-57)%38)/2,by omega,by omega⟩

theorem even (n : ℕ) (h : 60 ≤ n) (hp : n%2=0) :
    ∃ x r : ℕ, r<20 ∧ n=20*(3+2*x)+2*r := by
  exact ⟨(n-60)/40,((n-60)%40)/2,by omega,by omega⟩

end DiscreteGeometry.SmallGale
