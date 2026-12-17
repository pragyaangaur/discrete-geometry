import Mathlib

namespace DiscreteGeometry.EqualGale

abbrev V := ℤ × ℤ × ℤ

def difference (p q : V) : V := (p.1-q.1,p.2.1-q.2.1,p.2.2-q.2.2)
def det (x y z : V) : ℤ :=
  let (a,b,c) := x
  let (d,e,f) := y
  let (g,h,i) := z
  a*(e*i-f*h)+b*(f*g-d*i)+c*(d*h-e*g)

def rows : List V :=
  [ (16, 9, 4),
    (16, 9, -4),
    (16, -9, 4),
    (16, -9, -4),
    (16, 4, 9),
    (16, 4, -9),
    (16, -4, 9),
    (16, -4, -9),
    (9, 16, 4),
    (9, 16, -4),
    (9, -16, 4),
    (9, -16, -4),
    (9, 4, 16),
    (9, 4, -16),
    (9, -4, 16),
    (9, -4, -16),
    (4, 16, 9),
    (4, 16, -9),
    (4, -16, 9),
    (4, -16, -9),
    (4, 9, 16),
    (4, 9, -16),
    (4, -9, 16),
    (4, -9, -16) ]


def dot (v w : V) : ℤ := v.1*w.1 + v.2.1*w.2.1 + v.2.2*w.2.2

def column (i : ℕ) (v : V) : ℤ :=
  if i = 0 then v.1 else if i = 1 then v.2.1 else v.2.2

def gram (i j : ℕ) := (rows.map (fun v => column i v * column j v)).sum

def third (x y : V) : List V → ℕ
  | [] => 0
  | z::zs => (det x y z).natAbs + third x y zs

def second (x : V) : List V → ℕ
  | [] => 0
  | y::ys => third x y ys + second x ys

def triples : List V → ℕ
  | [] => 0
  | x::xs => second x xs + triples xs

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

theorem lengths : rows.length = 24 ∧ rows.all (fun x => dot x x == 353) = true := by
  decide +kernel

theorem tight : ∀ i j : Fin 3, gram i.val j.val = if i = j then 2824 else 0 := by
  decide +kernel

theorem total : triples rows = 5873456 := by decide +kernel

theorem positive_part (x : ℝ) : max x 0 = (|x|+x)/2 := by
  rcases le_total 0 x with h|h
  · rw [max_eq_left h, abs_of_nonneg h]; ring
  · rw [max_eq_right h, abs_of_nonpos h]; ring

theorem alternate (a b : ℝ) (h : a*b ≤ 0) : |a-b|=|a|+|b| := by
  rcases le_total 0 a with ha|ha <;> rcases le_total 0 b with hb|hb
  · have hz : a=0 ∨ b=0 := mul_eq_zero.mp (le_antisymm h (mul_nonneg ha hb))
    rcases hz with rfl|rfl <;> simp
  · rw [abs_of_nonneg (sub_nonneg.mpr (hb.trans ha)), abs_of_nonneg ha, abs_of_nonpos hb]
    ring
  · rw [abs_of_nonpos (sub_nonpos.mpr (ha.trans hb)), abs_of_nonpos ha, abs_of_nonneg hb]
    ring
  · have hz : a=0 ∨ b=0 := mul_eq_zero.mp (le_antisymm h (mul_nonneg_of_nonpos_of_nonpos ha hb))
    rcases hz with rfl|rfl <;> simp

theorem quotient (n : ℕ) (h : 1655 ≤ n) :
    68 ≤ (n-23)/24 ∧ 23 ≤ n-24*((n-23)/24) ∧ n-24*((n-23)/24) ≤ 46 := by
  omega

theorem ratio (s n : ℝ) (hs : 1632 ≤ s) (hn : n ≤ s+46) :
    1629*n ≤ 1678*(s-3) := by linarith

theorem numeric :
    10000^2*2824^3*24^3*1678^3 < (31415:ℕ)^2*5873456^2*1629^3 := by norm_num

theorem scaled (s n : ℝ) (hs : 1632 ≤ s) (hn : n ≤ s+46) (hp : 0 < n) :
    10000^2*2824^3*24^3*n^3 < 31415^2*5873456^2*(s-3)^3 := by
  have h := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 1629*n) (ratio s n hs hn) 3
  have h' : 0 < (s-3)^3 := pow_pos (by linarith) _
  nlinarith only [h,h']

end DiscreteGeometry.EqualGale
