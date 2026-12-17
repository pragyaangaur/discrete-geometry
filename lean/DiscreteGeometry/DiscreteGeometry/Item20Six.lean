import Mathlib

/-! The five width tests for spatial paths of six steps. Each bit records
the sign of a triple in lexicographic order. Bit 19 is fixed to zero. -/
namespace DiscreteGeometry.Six

abbrev Word := ℕ

def mixed (x y m : Word) : Bool := (x &&& m != 0) && (y &&& m != 0)

def two (a b c d e f : Bool) : Bool :=
  (a && (b || c || d || e || f)) || (b && (c || d || e || f)) ||
  (c && (d || e || f)) || (d && (e || f)) || (e && f)

def test0 (x y : Word) : Bool :=
  two (mixed x y 15) (mixed x y 112) (mixed x y 384) (mixed x y 7168) (mixed x y 24576) (mixed x y 196608)

def test1 (x y : Word) : Bool :=
  two (mixed x y 819712) (mixed x y 147712) (mixed x y 4160) (mixed x y 73856) (mixed x y 2080) (mixed x y 1040)

def test2 (x y : Word) : Bool :=
  two (mixed x y 840) (mixed x y 164) (mixed x y 3) (mixed x y 53248) (mixed x y 3072) (mixed x y 393216)

def test3 (x y : Word) : Bool :=
  two (mixed x y 15) (mixed x y 112) (mixed x y 768) (mixed x y 7168) (mixed x y 49152) (mixed x y 786432)

def test4 (x y : Word) : Bool :=
  two (mixed x y 840) (mixed x y 164) (mixed x y 18) (mixed x y 7168) (mixed x y 24576) (mixed x y 393216)

/-- x and y record the positions already assigned negative and positive signs. -/
def prune (x y : Word) : Bool :=
  test0 x y || test1 x y || test2 x y || test3 x y || test4 x y

def collect : ℕ → Word → Word → List Word
  | 0, x, y => if prune x y then [] else [x]
  | n+1, x, y => if prune x y then [] else
    collect n x (y+2^n) ++ collect n (x+2^n) y

def extendBits (f : ℕ → Bool) : ℕ → Word → Word → Option Word
  | 0, x, y => if prune x y then none else some x
  | n+1, x, y => if prune x y then none else
    if f n then extendBits f n (x+2^n) y else extendBits f n x (y+2^n)

lemma complete (f : ℕ → Bool) (n x y w : ℕ)
    (h : extendBits f n x y = some w) : w ∈ collect n x y := by
  induction n generalizing x y with
  | zero =>
    simp only [extendBits, collect] at *
    split at h <;> simp_all
  | succ n ih =>
    rw [extendBits] at h
    rw [collect]
    split
    · rename_i hp
      simp [hp] at h
    · rename_i hp
      rw [ite_eq_right hp] at h
      rw [List.mem_append]
      split at h
      · exact Or.inr (ih _ _ h)
      · exact Or.inl (ih _ _ h)

/-- Integer coefficient of a sorted triple with zero-based index t. -/
def entry (x skipIdx t : ℕ) : ℤ :=
  if skipIdx = t then 0 else if x.testBit t then -1 else 1

/-- Rows of contraction by a coordinate vector. Columns are lexicographic pairs. -/
def row (x skipIdx : ℕ) : ℕ → List ℤ
  | 0 => [0, 0, 0, 0, 0,
      entry x skipIdx 0, entry x skipIdx 1, entry x skipIdx 2, entry x skipIdx 3, entry x skipIdx 4,
      entry x skipIdx 5, entry x skipIdx 6, entry x skipIdx 7, entry x skipIdx 8, entry x skipIdx 9]
  | 1 => [0, -entry x skipIdx 0, -entry x skipIdx 1, -entry x skipIdx 2, -entry x skipIdx 3,
      0, 0, 0, 0, entry x skipIdx 10,
      entry x skipIdx 11, entry x skipIdx 12, entry x skipIdx 13, entry x skipIdx 14, entry x skipIdx 15]
  | 2 => [entry x skipIdx 0, 0, -entry x skipIdx 4, -entry x skipIdx 5, -entry x skipIdx 6,
      0, -entry x skipIdx 10, -entry x skipIdx 11, -entry x skipIdx 12, 0,
      0, 0, entry x skipIdx 16, entry x skipIdx 17, entry x skipIdx 18]
  | 3 => [entry x skipIdx 1, entry x skipIdx 4, 0, -entry x skipIdx 7, -entry x skipIdx 8,
      entry x skipIdx 10, 0, -entry x skipIdx 13, -entry x skipIdx 14, 0,
      -entry x skipIdx 16, -entry x skipIdx 17, 0, 0, entry x skipIdx 19]
  | 4 => [entry x skipIdx 2, entry x skipIdx 5, entry x skipIdx 7, 0, -entry x skipIdx 9,
      entry x skipIdx 11, entry x skipIdx 13, 0, -entry x skipIdx 15, entry x skipIdx 16,
      0, -entry x skipIdx 18, 0, -entry x skipIdx 19, 0]
  | 5 => [entry x skipIdx 3, entry x skipIdx 6, entry x skipIdx 8, entry x skipIdx 9, 0,
      entry x skipIdx 12, entry x skipIdx 14, entry x skipIdx 15, 0, entry x skipIdx 17,
      entry x skipIdx 18, 0, entry x skipIdx 19, 0, 0]
  | _ => []

def dot : List ℤ → List ℤ → ℤ
  | a :: r, b :: s => a*b + dot r s
  | _, _ => 0

def gap (x skipIdx i j : ℕ) : ℤ :=
  (if i = j then 107 else 0) - 6 * dot (row x skipIdx i) (row x skipIdx j)

def det3 (a b c d e f g h i : ℤ) : ℤ :=
  a*(e*i-f*h) - b*(d*i-f*g) + c*(d*h-e*g)

/-- Leading principal minors on coordinates 0,b₁,k,l by cofactor expansion. -/
def positive (x skipIdx b₁ k l : ℕ) : Bool :=
  let m := gap x skipIdx
  let a := m 0 0
  let b := m 0 b₁
  let c := m 0 k
  let d := m 0 l
  let e := m b₁ b₁
  let f := m b₁ k
  let g := m b₁ l
  let h := m k k
  let i := m k l
  let j := m l l
  let D := a * det3 e f g f h i g i j - b * det3 b f g c h i d i j +
    c * det3 b e g c f i d g j - d * det3 b e f c f h d g i
  decide (0 < a) && decide (0 < a*e-b*b) && decide (0 < det3 a b c b e f c f h) &&
    decide (0 < D)

def checks (x skipIdx : ℕ) : Bool :=
  positive x skipIdx 1 2 4 || positive x skipIdx 2 3 5

def casesTable : List (ℕ × ℕ × ℕ) := [
  (1, 0, 1),
  (2, 0, 1),
  (3, 0, 2),
  (4, 0, 2),
  (8, 0, 3),
  (16, 4, 5),
  (32, 4, 5),
  (64, 4, 6),
  (128, 7, 8),
  (256, 7, 8),
  (512, 9, 15),
  (1024, 10, 11),
  (2048, 10, 11),
  (4096, 10, 12),
  (8192, 13, 14),
  (16384, 13, 14),
  (32768, 9, 15),
  (65536, 16, 17),
  (131072, 16, 17),
  (262143, 9, 18),
  (262144, 9, 18),
  (524287, 9, 19)]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem classify : collect 19 0 524288 = 0 :: casesTable.map Prod.fst := by
  decide +kernel

theorem residual_pair : casesTable.all (fun p =>
    p.1.testBit p.2.1 != p.1.testBit p.2.2) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem certificates : casesTable.all (fun p =>
    checks p.1 p.2.1 && checks p.1 p.2.2) = true := by
  decide +kernel

theorem uniform_row : (List.range 6).map (fun i => dot (row 0 20 0) (row 0 20 i)) =
    [10,6,0,-2,0,6] := by decide +kernel

/-- Distance to the equal-norm cone after the orthogonal Plücker split. -/
theorem cone_gap {a b t : ℝ} (ha : a^2 = 4) (hb : b^2 = 2) :
    (1:ℝ)/6 < (a-t)^2 + (b-t)^2 := by
  have h : a*b < 17/6 := by
    have he : (a*b)^2 = 8 := by rw [mul_pow, ha, hb]; norm_num
    nlinarith
  nlinarith [sq_nonneg (a+b-2*t)]

theorem product_gap {g r : ℝ} (h : 107*r^6 ≤ 108*g^6) :
    (107:ℝ)/6 * (2*r^2)^3 ≤ (12*g^3)^2 := by
  linarith

end DiscreteGeometry.Six
