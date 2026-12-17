import Mathlib

namespace DiscreteGeometry.DiskLimit

abbrev V := ℤ × ℤ × ℤ

def sub (a b : V) : V := (a.1-b.1,a.2.1-b.2.1,a.2.2-b.2.2)
def dot (a b : V) : ℤ := a.1*b.1+a.2.1*b.2.1+a.2.2*b.2.2
def cross (a b : V) : V :=
  (a.2.1*b.2.2-a.2.2*b.2.1,a.2.2*b.1-a.1*b.2.2,a.1*b.2.1-a.2.1*b.1)

def pts : List V := [
  (0, 0, 0),
  (18, -13, -45),
  (30, -20, -93),
  (37, -21, -143),
  (39, -15, -193),
  (36, -2, -241),
  (30, 19, -286),
  (21, 46, -327),
  (10, 80, -362),
  (-1, 119, -391),
  (-12, 163, -413),
  (28, 188, -429),
  (64, 220, -442),
  (96, 258, -450),
  (123, 300, -453),
  (145, 345, -450),
  (161, 391, -441),
  (172, 437, -425),
  (178, 481, -402),
  (180, 522, -373),
  (178, 558, -338),
  (211, 536, -369),
  (248, 513, -393),
  (289, 490, -409),
  (333, 469, -417),
  (379, 451, -418),
  (426, 437, -411),
  (473, 428, -398),
  (519, 425, -379),
  (563, 429, -355),
  (603, 440, -328)]

def pt (i : ℕ) : V := pts[i]?.getD (0,0,0)
def edge (i : ℕ) := sub (pt (i+1)) (pt i)
def sq (i : ℕ) := dot (edge i) (edge i)
def triple (i j k : ℕ) := dot (pt i) (cross (pt j) (pt k))
abbrev Face := ℕ × ℕ × ℕ
def faceDet (f : Face) := triple f.1 f.2.1 f.2.2

def first : List Face := [(0, 1, 2),
  (0, 2, 3),
  (0, 3, 4),
  (0, 4, 5),
  (0, 5, 6),
  (0, 6, 7),
  (0, 7, 8),
  (0, 8, 9),
  (0, 9, 10),
  (0, 10, 20),
  (0, 20, 30),
  (10, 11, 12),
  (10, 12, 13),
  (10, 13, 14),
  (10, 14, 15),
  (10, 15, 16),
  (10, 16, 17),
  (10, 17, 18),
  (10, 18, 19),
  (10, 19, 20),
  (20, 21, 30),
  (21, 22, 30),
  (22, 23, 30),
  (23, 24, 30),
  (24, 25, 30),
  (25, 26, 30),
  (26, 27, 30),
  (27, 28, 30),
  (28, 29, 30)]
def second : List Face := [(0, 1, 30),
  (1, 2, 30),
  (2, 3, 30),
  (3, 4, 30),
  (4, 5, 30),
  (5, 6, 30),
  (6, 7, 29),
  (6, 29, 30),
  (7, 8, 28),
  (7, 28, 29),
  (8, 9, 12),
  (8, 12, 28),
  (9, 10, 11),
  (9, 11, 12),
  (12, 13, 27),
  (12, 27, 28),
  (13, 14, 27),
  (14, 15, 25),
  (14, 25, 26),
  (14, 26, 27),
  (15, 16, 25),
  (16, 17, 23),
  (16, 23, 24),
  (16, 24, 25),
  (17, 18, 22),
  (17, 22, 23),
  (18, 19, 22),
  (19, 20, 21),
  (19, 21, 22)]

def tests (s : ℤ) (f : Face) : Bool :=
  let a := pt f.1
  let n := cross (sub (pt f.2.1) a) (sub (pt f.2.2) a)
  (List.range 31).all fun i =>
    i == f.1 || i == f.2.1 || i == f.2.2 || decide (336 ≤ s * dot n (sub (pt i) a))

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem count : pts.length=31 ∧ first.length=29 ∧ second.length=29 := by decide
theorem support_first : first.all (tests 1) = true := by decide +kernel
theorem support_second : second.all (tests (-1)) = true := by decide +kernel
theorem steps : (List.range 30).all (fun i =>
    decide (2441 ≤ sq i ∧ sq i ≤ 2550 ∧ 3154 ≤ dot (pt 30) (edge i))) = true := by
  decide +kernel
theorem energy : 30 * ((List.range 30).map sq).sum = 2245770 := by decide +kernel
theorem signed : ((List.range 30).map (fun i => triple 30 i (i+1))).sum = 85098081 := by
  decide +kernel
theorem values : (first.map faceDet).sum = -60598400 ∧
    (second.map faceDet).sum = 95312537 := by decide +kernel
theorem disk : 27*(3141:ℤ)^2*(85098081-2*(-60598400))^2 >
    1000^2*2245770^3 := by norm_num
theorem hull : 27*(22:ℤ)^2*(95312537-(-60598400))^2 <
    7^2*(30^2*2441)^3 := by norm_num
theorem pi_bounds : 3141/1000 < Real.pi ∧ Real.pi < 22/7 := by
  constructor <;> linarith [Real.pi_gt_d4,Real.pi_lt_d4]

end DiscreteGeometry.DiskLimit
