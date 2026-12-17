import Mathlib

namespace DiscreteGeometry.ZonoLift

abbrev Vec := ℤ × ℤ × ℤ

def volume (x y z : Vec) : ℕ :=
  let (a,b,c) := x
  let (d,e,f) := y
  let (g,h,i) := z
  (a*(e*i-f*h)+b*(f*g-d*i)+c*(d*h-e*g)).natAbs

def bounded (x : Vec) : Bool :=
  let (a,b,c) := x
  let r := a*a+b*b+c*c
  decide (0 < r ∧ r ≤ 10000000000)

abbrev Row := Vec × ℕ
abbrev Cubic := ℕ × ℕ × ℕ × ℕ

def term (x y z : Row) : Cubic :=
  let d := volume x.1 y.1 z.1
  let a := x.2
  let b := y.2
  let c := z.2
  (d*a*b*c,d*(a*b+a*c+b*c),d*(a+b+c),d)

def plus (p q : Cubic) : Cubic :=
  (p.1+q.1,p.2.1+q.2.1,p.2.2.1+q.2.2.1,p.2.2.2+q.2.2.2)

def third (x y : Row) : List Row → Cubic
  | [] => (0,0,0,0)
  | z::zs => plus (term x y z) (third x y zs)

def second (x : Row) : List Row → Cubic
  | [] => (0,0,0,0)
  | y::ys => plus (third x y ys) (second x ys)

def triples : List Row → Cubic
  | [] => (0,0,0,0)
  | x::xs => plus (second x xs) (triples xs)

def test (u : List Vec) (w : List ℕ) : Bool :=
  let n := w.sum
  let q := u.length
  let (a,b,c,d) := triples (u.zip w)
  u.all bounded && w.all (fun t => t == 1 || t == 2) &&
    decide (q = w.length ∧
      6141*n^3*10^10 < a+20000*n*10^10 ∧
      (q = 11 → (6141*3*q*n^2*10^10 < b+20000*q*10^10 ∧
       6141*3*q^2*n*10^10 < c ∧ 6141*q^3*10^10 < d)))

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def u6 : List Vec :=
  [ (0, 51449, 85749),
    (85749, 0, 51449),
    (51449, 85749, 0),
    (0, 51449, -85749),
    (-85749, 0, 51449),
    (51449, -85749, 0) ]

def u7 : List Vec :=
  [ (31414, 89547, 31533),
    (27519, 65049, -70790),
    (-33643, 51389, 78912),
    (41304, -88871, 19894),
    (40105, 3470, 91539),
    (90712, 16567, -38688),
    (-95828, 8465, -27299) ]

def u8 : List Vec :=
  [ (53054, -82371, -20002),
    (77768, -15339, -60965),
    (11729, 81070, 57359),
    (59292, 15853, 78950),
    (-13499, -26601, 95446),
    (-43034, 75264, -49833),
    (-54342, -76620, 34293),
    (-95684, -23774, -16712) ]

def u9 : List Vec :=
  [ (-88745, 19055, -41966),
    (-52937, -36240, -76708),
    (-57822, -77764, -24684),
    (-75515, 11673, 64506),
    (-29308, 78907, -53987),
    (71937, -59579, -35711),
    (65068, 52300, -55052),
    (6290, -95306, -29617),
    (2231, -23570, 97156) ]

def u10 : List Vec :=
  [ (74021, 11260, -66287),
    (39970, -87360, 27758),
    (-46912, -62624, -62268),
    (55964, -58359, -58839),
    (-12331, 39474, -91047),
    (43502, 72077, -53966),
    (-91778, 38073, -11272),
    (5030, 93535, 35011),
    (-39468, -2279, -91853),
    (92999, 35979, 7524) ]

def u11 : List Vec :=
  [ (35140, -93048, -10352),
    (62359, -43248, 65121),
    (-54576, -60312, 58170),
    (-86957, -34817, -35015),
    (87883, -47701, 983),
    (40575, 91366, -2391),
    (7482, -56672, 82050),
    (21657, 72945, 64884),
    (27348, 16605, 94743),
    (53384, -41789, -73509),
    (86430, 8349, -49599) ]

theorem case6 : test u6 [1, 1, 1, 1, 1, 1] = true := by decide +kernel
theorem case7 : test u7 [1, 1, 1, 1, 1, 1, 1] = true := by decide +kernel
theorem case8 : test u8 [1, 1, 1, 1, 1, 1, 1, 1] = true := by decide +kernel
theorem case9 : test u9 [1, 1, 1, 1, 1, 1, 1, 1, 1] = true := by decide +kernel
theorem case10 : test u10 [1, 1, 1, 1, 1, 1, 1, 1, 1, 1] = true := by decide +kernel
theorem case11 : test u11 [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] = true := by decide +kernel
theorem case12 : test u11 [1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1] = true := by decide +kernel
theorem case13 : test u11 [2, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1] = true := by decide +kernel
theorem case14 : test u11 [1, 1, 1, 2, 1, 1, 2, 1, 1, 2, 1] = true := by decide +kernel
theorem case15 : test u11 [2, 1, 1, 2, 1, 1, 2, 1, 1, 2, 1] = true := by decide +kernel
theorem case16 : test u11 [2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 1] = true := by decide +kernel
theorem case17 : test u11 [2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 1] = true := by decide +kernel
theorem case18 : test u11 [2, 1, 1, 2, 1, 2, 2, 1, 2, 2, 2] = true := by decide +kernel
theorem case19 : test u11 [2, 1, 2, 2, 2, 2, 2, 1, 2, 2, 1] = true := by decide +kernel
theorem case20 : test u11 [2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 1] = true := by decide +kernel
theorem case21 : test u11 [2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2] = true := by decide +kernel

theorem term_identity (a b c x : ℝ) :
    (a+x)*(b+x)*(c+x) = a*b*c+(a*b+a*c+b*c)*x+(a+b+c)*x^2+x^3 := by ring

theorem cylinder (a b c d x : ℝ) (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (hx : 0 ≤ x) : 0 < a+b*x+c*x^2+d*x^3 := by positivity

theorem cauchy (a b x y : ℝ) : (a*x+b*y)^2 ≤ (a^2+b^2)*(x^2+y^2) := by
  nlinarith [sq_nonneg (a*y-b*x)]

theorem allowance (a b : ℝ) (ha : 55/1000 ≤ a)
    (hb : b ≤ (1:ℝ)/(108*24*27)*540/539) :
    a^2+b < (a+14/100000)^2 := by nlinarith

theorem cot_constant (p r : ℝ) (hp : 31415/10000 ≤ p)
    (hr : 1732/1000 ≤ r) (hu : r ≤ 1733/1000) :
    1 < 6127/100000 * (3*r*p) ∧ 1/5 * (9*r) < p := by
  constructor
  · nlinarith
  · linarith

theorem floor_bound (k : ℝ) (hk : 6 ≤ k) :
    55/1000 ≤ 6127/100000-1/(5*k^2) := by
  have h : 1/(5*k^2) ≤ 1/180 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    nlinarith
  linarith

end DiscreteGeometry.ZonoLift
