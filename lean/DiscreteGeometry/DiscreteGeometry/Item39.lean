import DiscreteGeometry.Item38

/-!
# Item 39 (partial). Source's table of polyhex minimiser counts for n ≤ 40 from Theorem C

Source (Part II, Section II.10, Theorem C) counts the polyhexes of minimum hull area with `n`
cells through `D0 = h0² − 12n + 3`, `h0 = λ(n) + 3`, `λ(n) = ⌈√(12n − 3)⌉ − 3`: in case (a),
`r(D0) > 0`, there are `F(D0) = ω(D0) r(D0)` minimisers up to translation and `G(D0)` up to all
symmetries. This file checks that for every `1 ≤ n ≤ 40` we are in case (a) and that these two
numbers are the entries of Source's table. It does not prove Theorem C (which rests on Theorem A of
II.10, item 25), so the counts of minimisers themselves are not proved here.
-/

namespace DiscreteGeometry.Item39

open DiscreteGeometry.Item38

/-- `λ(n) = ⌈√(12n − 3)⌉ − 3`, written with the integer square root: for `n ≥ 1`,
`⌈√(12n − 3)⌉ = ⌊√(12n − 4)⌋ + 1`. -/
def lam (n : ℕ) : ℕ := Nat.sqrt (12 * n - 4) + 1 - 3

lemma lam_spec (n : ℕ) (hn : 1 ≤ n) :
    ((lam n + 3 : ℕ) : ℤ) = ⌈Real.sqrt (12 * n - 3)⌉ := by
  have hs := Nat.sqrt_le' (12 * n - 4)
  have hs' := Nat.lt_succ_sqrt' (12 * n - 4)
  have h3 : 3 ≤ Nat.sqrt (12 * n - 4) + 1 := by
    have : 2 ≤ Nat.sqrt (12 * n - 4) := Nat.le_sqrt'.mpr (by omega)
    omega
  rw [eq_comm, Int.ceil_eq_iff]
  set s := Nat.sqrt (12 * n - 4)
  have e : lam n + 3 = s + 1 := by unfold lam; omega
  rw [e]
  push_cast
  have hx : (0 : ℝ) ≤ 12 * n - 3 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  constructor
  · rw [show (s : ℝ) + 1 - 1 = s by ring, Real.lt_sqrt (by positivity)]
    have : s ^ 2 ≤ 12 * n - 4 := by nlinarith
    have : (s : ℝ) ^ 2 ≤ 12 * n - 4 := by
      have h := (Nat.cast_le (α := ℝ)).mpr this
      push_cast [Nat.cast_sub (by omega : 4 ≤ 12 * n)] at h
      linarith
    linarith
  · rw [Real.sqrt_le_left (by positivity)]
    have : 12 * n - 4 < (s + 1) ^ 2 := by nlinarith
    have : (12 * n - 4 : ℝ) + 1 ≤ ((s : ℝ) + 1) ^ 2 := by
      have h := (Nat.cast_le (α := ℝ)).mpr (Nat.succ_le_of_lt this)
      push_cast [Nat.cast_sub (by omega : 4 ≤ 12 * n)] at h
      linarith
    linarith

/-- `D0 = (λ(n) + 3)² − 12n + 3`. -/
def D0 (n : ℕ) : ℕ := (lam n + 3) ^ 2 + 3 - 12 * n

/-- Source's table: numbers of minimisers up to all symmetries, `n = 1, …, 40`. -/
def symTab : List ℕ := [1, 1, 1, 1, 1, 2, 1, 1, 2, 1, 1, 1, 2, 1, 1, 1, 1, 2, 1, 1,
  1, 2, 2, 1, 1, 1, 1, 2, 2, 1, 2, 1, 1, 2, 1, 2, 1, 2, 1, 1]

/-- Source's table: numbers of minimisers up to translation, `n = 1, …, 40`. -/
def transTab : List ℕ := [1, 3, 2, 3, 6, 8, 1, 6, 9, 3, 12, 2, 9, 3, 6, 6, 12, 8, 1, 6,
  6, 12, 9, 3, 2, 12, 2, 12, 9, 3, 18, 6, 6, 6, 12, 8, 1, 18, 6, 6]

lemma table_check : ∀ n < 41, 1 ≤ n → D0 n ≤ 427 ∧ 0 < rFast (D0 n) ∧
    (if D0 n % 3 = 0 then 2 else 1) * rFast (D0 n) = 2 * transTab.getD (n - 1) 0 ∧
    GN (D0 n) = 24 * symTab.getD (n - 1) 0 := by
  decide +kernel

/-- **Theorem C arithmetic for `n ≤ 40`.** For `1 ≤ n ≤ 40`, `r(D0) > 0` (case (a)),
`F(D0) = ω(D0) r(D0)` is the count up to translation and `G(D0)` the count up to symmetry in
Source's table. -/
theorem source_table (n : ℕ) (h1 : 1 ≤ n) (h40 : n ≤ 40) :
    0 < r (D0 n) ∧ omega (D0 n) * r (D0 n) = transTab.getD (n - 1) 0 ∧
      G (D0 n) = symTab.getD (n - 1) 0 := by
  obtain ⟨hD, hpos, hF, hG⟩ := table_check n (by omega) h1
  rw [r_eq _ hD, rB_fast _ hD, G_eq_GN _ hD, hG]
  refine ⟨hpos, ?_, by push_cast; ring⟩
  have hF' : ((if D0 n % 3 = 0 then 2 else 1 : ℕ) : ℚ) * (rFast (D0 n) : ℚ) =
      2 * (transTab.getD (n - 1) 0 : ℚ) := by exact_mod_cast hF
  unfold omega
  split_ifs at hF' ⊢ <;> push_cast at hF' <;> linarith

end DiscreteGeometry.Item39
