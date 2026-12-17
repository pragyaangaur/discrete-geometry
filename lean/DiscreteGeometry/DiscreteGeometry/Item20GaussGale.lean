import Mathlib

namespace DiscreteGeometry.GaussGale

abbrev Poly := List ℤ

def add : Poly → Poly → Poly
  | [], b => b
  | a, [] => a
  | x::xs, y::ys => (x+y)::add xs ys

def scale (a : ℤ) (p : Poly) : Poly := p.map (a*·)

def mul : Poly → Poly → Poly
  | [], _ => []
  | a::as', b => add (scale a b) (0::mul as' b)

def diff (p : Poly) : Poly := p.tail.zipWith (fun a i => a*((i:ℤ)+1)) (List.range p.tail.length)

def L : Poly := [1000000,-293000,-1919000,-2148500,-997600,-230400]
def N : Poly := [0,1707000,3576000,3172500,1131200,230400]
def K := add L N
def J := add (mul (diff N) L) (scale (-1) (mul N (diff L)))
def square := mul K K
def bracket := add (scale 1000 (mul (add K L) square)) (scale 408 (mul L (mul N N)))
def numerator := add (scale 2000 (mul N.tail (mul square square))) (scale (-1) (mul J bracket))

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem signs : numerator.head? = some 0 ∧ numerator.length = 25 ∧ numerator.getLast? = some 0 ∧
    (numerator.tail.take 23).all (fun x => decide (0 < x)) = true := by decide +kernel

def value (p : Poly) (a : ℤ) : ℤ :=
  (p.zipIdx.map (fun x => x.1*a^x.2*10000^(5-x.2))).sum

theorem saddle : value N 2607 < value L 2607 ∧ value L 2608 < value N 2608 := by
  decide +kernel

theorem endpoint :
    (74/10:ℝ)^2*(314/100)*(1+17/1000) > 64*(2719/1000) := by norm_num

theorem lower :
    (707/1000:ℝ)^2 < 1/2 ∧ (288/1000:ℝ)^2 < 1/12 ∧
    68/1000 < (314/100:ℝ)^2/144 := by norm_num

theorem cone_sum (t : ℝ) :
    2*(2*(3/16-t/2)+(1/8+t/2))=1-t := by ring

theorem covariance (a b c : ℝ) :
    (a-b+c)^2 = a^2+b^2+c^2-2*a*b+2*a*c-2*b*c := by ring

theorem metric (p t : ℝ) (hp : p ≤ 1/2) (ht : 0 ≤ t) : 1/2 ≤ 1+t-p := by linarith

theorem trace (t p : ℝ) :
    ((1+t-p)+(1-t))/2 = 1-p/2 := by ring

theorem dilution (n k : ℕ) (hn : 4*k ≤ n) : 2*k ≤ n/2 := by omega

end DiscreteGeometry.GaussGale
