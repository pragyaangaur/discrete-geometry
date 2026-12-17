import Mathlib

/-!
# Item 34: the generating function of Conclusion 3.2 (Source, Part I)

Theorem 2 of Part I gives the number `c₂(n)` of polyominoes with `n` cells and maximum convex
hull area:

* `n ≡ 0 (mod 4)`: `(n³ - 2n² + 4n)/16`,
* `n ≡ 1 (mod 4)`: `(n³ - 2n² + 13n + 20)/32`,
* `n ≡ 2 (mod 4)`: `(n³ - 2n² + 4n + 8)/16`,
* `n ≡ 3 (mod 4)`: `(n³ - 2n² + 5n + 8)/32`.

Conclusion 3.2 states that the ordinary generating function is
`(1 + x - x² - x³ + 2x⁵ + 8x⁶ + 2x⁷ + 4x⁸ + 2x⁹ - x¹⁰ + x¹²) / ((1 - x²)² (1 - x⁴)²)`.

The formula of Theorem 2 is taken here as the definition `c2`. The rational function has
constant term `1`, while the formula gives `0` at `n = 0`, so the identity holds for the series
`1 + Σ_{n ≥ 1} c₂(n) xⁿ`; this is `c2gf`.
-/

open PowerSeries

namespace DiscreteGeometry

/-- Source's counting formula (Theorem 2 of Part I), as a rational number. -/
def c2 (n : ℕ) : ℚ :=
  if n % 4 = 0 then ((n : ℚ) ^ 3 - 2 * n ^ 2 + 4 * n) / 16
  else if n % 4 = 1 then ((n : ℚ) ^ 3 - 2 * n ^ 2 + 13 * n + 20) / 32
  else if n % 4 = 2 then ((n : ℚ) ^ 3 - 2 * n ^ 2 + 4 * n + 8) / 16
  else ((n : ℚ) ^ 3 - 2 * n ^ 2 + 5 * n + 8) / 32

/-- The coefficients of the generating function: `1` at `n = 0`, `c₂(n)` for `n ≥ 1`. -/
def c2gf (n : ℕ) : ℚ := if n = 0 then 1 else c2 n

/-- The numerator of Conclusion 3.2. -/
noncomputable def numer : PowerSeries ℚ :=
  1 + X - X ^ 2 - X ^ 3 + 2 * X ^ 5 + 8 * X ^ 6 + 2 * X ^ 7 + 4 * X ^ 8 + 2 * X ^ 9 - X ^ 10 +
    X ^ 12

lemma coeff_Xpow_mul (k n : ℕ) (f : ℕ → ℚ) :
    coeff n (X ^ k * mk f) = if k ≤ n then f (n - k) else 0 := by
  rw [coeff_X_pow_mul']; simp

lemma c2_shift (n k : ℕ) (hk : k ≤ n) (r : ℕ) (hr : (n - k) % 4 = r) :
    c2 (n - k) = if r = 0 then (((n : ℚ) - k) ^ 3 - 2 * ((n : ℚ) - k) ^ 2 + 4 * ((n : ℚ) - k)) / 16
      else if r = 1 then (((n : ℚ) - k) ^ 3 - 2 * ((n : ℚ) - k) ^ 2 + 13 * ((n : ℚ) - k) + 20) / 32
      else if r = 2 then (((n : ℚ) - k) ^ 3 - 2 * ((n : ℚ) - k) ^ 2 + 4 * ((n : ℚ) - k) + 8) / 16
      else (((n : ℚ) - k) ^ 3 - 2 * ((n : ℚ) - k) ^ 2 + 5 * ((n : ℚ) - k) + 8) / 32 := by
  simp only [c2, hr, Nat.cast_sub hk]

/-- **Conclusion 3.2.** `(1 - x²)² (1 - x⁴)² · (1 + Σ_{n≥1} c₂(n) xⁿ)` is the numerator. -/
theorem conclusion32 : (1 - X ^ 2) ^ 2 * (1 - X ^ 4) ^ 2 * mk c2gf = numer := by
  have hD : ((1 - X ^ 2) ^ 2 * (1 - X ^ 4) ^ 2 : PowerSeries ℚ) =
      1 - 2 * X ^ 2 - X ^ 4 + 4 * X ^ 6 - X ^ 8 - 2 * X ^ 10 + X ^ 12 := by ring
  rw [hD]
  ext n
  have e2 : ∀ (c : ℚ) (k : ℕ), coeff n ((C c : PowerSeries ℚ) * X ^ k * mk c2gf)
      = c * (if k ≤ n then c2gf (n - k) else 0) := by
    intro c k; rw [mul_assoc, coeff_C_mul, coeff_Xpow_mul]
  have e1 : ∀ k : ℕ, coeff n ((X ^ k : PowerSeries ℚ) * mk c2gf)
      = (if k ≤ n then c2gf (n - k) else 0) := fun k => coeff_Xpow_mul k n c2gf
  have expand : (1 - 2 * X ^ 2 - X ^ 4 + 4 * X ^ 6 - X ^ 8 - 2 * X ^ 10 + X ^ 12 :
      PowerSeries ℚ) * mk c2gf
      = X ^ 0 * mk c2gf - C 2 * X ^ 2 * mk c2gf - X ^ 4 * mk c2gf + C 4 * X ^ 6 * mk c2gf
        - X ^ 8 * mk c2gf - C 2 * X ^ 10 * mk c2gf + X ^ 12 * mk c2gf := by
    simp only [map_ofNat, pow_zero]; ring
  have nexp : numer = X ^ 0 + X ^ 1 - X ^ 2 - X ^ 3 + C 2 * X ^ 5 + C 8 * X ^ 6 + C 2 * X ^ 7
      + C 4 * X ^ 8 + C 2 * X ^ 9 - X ^ 10 + X ^ 12 := by
    simp only [numer, map_ofNat, pow_zero, pow_one]
  rw [expand, nexp]
  simp only [map_add, map_sub, e1, e2, coeff_X_pow, coeff_C_mul]
  rcases Nat.lt_or_ge n 13 with h | h
  · interval_cases n <;> simp [c2gf, c2] <;> norm_num
  · obtain ⟨m, r, hr, rfl⟩ : ∃ m r, r < 4 ∧ n = 4 * m + r + 12 :=
      ⟨(n - 12) / 4, (n - 12) % 4, Nat.mod_lt _ (by norm_num), by omega⟩
    have hz : ∀ k ≤ 12, c2gf (4 * m + r + 12 - k) = c2 (4 * m + r + 12 - k) := by
      intro k hk; simp only [c2gf]; rw [if_neg (by omega)]
    simp only [show (0 : ℕ) ≤ 4 * m + r + 12 from by omega, show 2 ≤ 4 * m + r + 12 from by omega,
      show 4 ≤ 4 * m + r + 12 from by omega, show 6 ≤ 4 * m + r + 12 from by omega,
      show 8 ≤ 4 * m + r + 12 from by omega, show 10 ≤ 4 * m + r + 12 from by omega,
      show 12 ≤ 4 * m + r + 12 from by omega, if_true,
      hz 0 (by norm_num), hz 2 (by norm_num), hz 4 (by norm_num), hz 6 (by norm_num),
      hz 8 (by norm_num), hz 10 (by norm_num), hz 12 (by norm_num)]
    simp only [show 4 * m + r + 12 ≠ 0 from by omega, show 4 * m + r + 12 ≠ 1 from by omega,
      show 4 * m + r + 12 ≠ 2 from by omega, show 4 * m + r + 12 ≠ 3 from by omega,
      show 4 * m + r + 12 ≠ 5 from by omega, show 4 * m + r + 12 ≠ 6 from by omega,
      show 4 * m + r + 12 ≠ 7 from by omega, show 4 * m + r + 12 ≠ 8 from by omega,
      show 4 * m + r + 12 ≠ 9 from by omega, show 4 * m + r + 12 ≠ 10 from by omega,
      show 4 * m + r + 12 ≠ 12 from by omega, if_false, mul_zero]
    interval_cases r
    all_goals
      rw [c2_shift _ 0 (by omega) _ rfl, c2_shift _ 2 (by omega) _ rfl,
        c2_shift _ 4 (by omega) _ rfl, c2_shift _ 6 (by omega) _ rfl,
        c2_shift _ 8 (by omega) _ rfl, c2_shift _ 10 (by omega) _ rfl,
        c2_shift _ 12 (by omega) _ rfl]
      norm_num [Nat.add_sub_cancel, Nat.add_mod, Nat.mul_mod_right]
      push_cast
      ring_nf

/-- The same statement as an equality of power series with the inverse of the denominator. -/
theorem conclusion32' :
    mk c2gf = numer * ((1 - X ^ 2) ^ 2 * (1 - X ^ 4) ^ 2 : PowerSeries ℚ)⁻¹ := by
  rw [PowerSeries.eq_mul_inv_iff_mul_eq (by simp), mul_comm, conclusion32]

end DiscreteGeometry
