import Mathlib

/-!
# Items 31 and 32: the arithmetic of lattice hexagons (Source II.10)

A lattice hexagon (a convex polyhex whose boundary edges run in the three lattice directions) is
described by integers `s, x, y, z ≥ 0` with `x + y, y + z, z + x ≤ s`: it is the lattice triangle
of side `s + 1` cells with corner triangles of sides `x, y, z` cut off. Its number of cells `n`
satisfies `12 n = 6 (s+1)(s+2) - 6 (x(x+1) + y(y+1) + z(z+1))`, and half its perimeter is
`h = 3s - x - y - z + 3`. These two formulas are Source's and are taken here as the definition of
`n` and `h` (they are not proved from a geometric model).

* `lemma101`: Lemma 10.1, `h² - 12n + 3 = 3t² + 4(a² + ab + b²)` with `t = s - x - y - z`,
  `a = x - y`, `b = y - z`.
* `lemma101_converse`: the converse of Lemma 10.1, recovering integer `s, x, y, z` from
  `h, t, a, b` under the two congruences.
* `dickson_necessity`: the elementary half of Lemma 10.2, `u² + 3v² + 3w² ≠ 9^k (3m + 2)`.
* `case_b_family` (item 32): for odd `c ≥ 13` and `n = (3c² - 23)/4`, the least `h` with
  `h² ≥ 12n - 3` is `h₀ = 3c`, `D₀ = h₀² - 12n + 3 = 72 = 9 (3·2 + 2)`, and no integers
  `t, a, b` satisfy the identity of Lemma 10.1 with `h = h₀`. So no lattice hexagon with `n`
  cells has the minimum perimeter `2h₀`.
-/

namespace DiscreteGeometry

/-- **Lemma 10.1.** -/
theorem lemma101 (s x y z n : ℤ)
    (hn : 12 * n = 6 * (s + 1) * (s + 2) - 6 * (x * (x + 1) + y * (y + 1) + z * (z + 1))) :
    (3 * s - x - y - z + 3) ^ 2 - 12 * n + 3
      = 3 * (s - x - y - z) ^ 2 + 4 * ((x - y) ^ 2 + (x - y) * (y - z) + (y - z) ^ 2) := by
  rw [hn]; ring

/-- **Converse of Lemma 10.1.** If `h² - 12n + 3 = 3t² + 4(a² + ab + b²)`, `h ≡ t + 1 (mod 2)` and
`σ ≡ a + 2b (mod 3)` with `σ = (h - 3 - 3t)/2`, then `z = (σ - a - 2b)/3`, `y = z + b`, `x = y + a`,
`s = t + σ` are integers with `h = 3s - x - y - z + 3`, `t = s - x - y - z`, `a = x - y`,
`b = y - z` and the cell-count formula for `n`. -/
theorem lemma101_converse (h t a b n : ℤ)
    (hid : h ^ 2 - 12 * n + 3 = 3 * t ^ 2 + 4 * (a ^ 2 + a * b + b ^ 2))
    (hpar : (h - 3 - 3 * t) % 2 = 0) (hmod : ((h - 3 - 3 * t) / 2 - a - 2 * b) % 3 = 0) :
    ∃ s x y z : ℤ, h = 3 * s - x - y - z + 3 ∧ t = s - x - y - z ∧ a = x - y ∧ b = y - z ∧
      12 * n = 6 * (s + 1) * (s + 2) - 6 * (x * (x + 1) + y * (y + 1) + z * (z + 1)) := by
  obtain ⟨σ, hσ⟩ : ∃ σ, h - 3 - 3 * t = 2 * σ := ⟨(h - 3 - 3 * t) / 2, by omega⟩
  have hσ' : (h - 3 - 3 * t) / 2 = σ := by omega
  rw [hσ'] at hmod
  obtain ⟨z, hz⟩ : ∃ z, σ - a - 2 * b = 3 * z := ⟨(σ - a - 2 * b) / 3, by omega⟩
  refine ⟨t + σ, z + b + a, z + b, z, by linarith, by linarith, by ring, by ring, ?_⟩
  have hh : h = 3 * t + 2 * σ + 3 := by linarith
  have hσz : σ = a + 2 * b + 3 * z := by linarith
  rw [hh, hσz] at hid
  rw [hσz]
  nlinarith [hid]

/-- **Lemma 10.2, necessity (elementary half).** `u² + 3v² + 3w²` is never `9^k (3m + 2)`. -/
theorem dickson_necessity : ∀ (k : ℕ) (u v w m : ℤ), 0 ≤ m →
    u ^ 2 + 3 * v ^ 2 + 3 * w ^ 2 ≠ 9 ^ k * (3 * m + 2) := by
  intro k
  induction k with
  | zero =>
    intro u v w m _ h
    have : u ^ 2 % 3 = 2 := by
      have : (u ^ 2 + 3 * v ^ 2 + 3 * w ^ 2) % 3 = 2 := by rw [h]; omega
      omega
    rcases (by omega : u % 3 = 0 ∨ u % 3 = 1 ∨ u % 3 = 2) with h3 | h3 | h3 <;>
      simp [pow_two, Int.mul_emod, h3] at this
  | succ k ih =>
    intro u v w m hm h
    have h9 : (9 : ℤ) ^ (k + 1) = 9 ^ k * 9 := pow_succ 9 k
    rw [h9] at h
    -- 3 divides u, then 3 divides v and w, then divide by 9
    have hu : u % 3 = 0 := by
      have : (u ^ 2 + 3 * v ^ 2 + 3 * w ^ 2) % 3 = 0 := by
        rw [h, show (9 : ℤ) ^ k * 9 * (3 * m + 2) = 3 * (9 ^ k * 3 * (3 * m + 2)) by ring]; simp
      have : u ^ 2 % 3 = 0 := by omega
      rcases (by omega : u % 3 = 0 ∨ u % 3 = 1 ∨ u % 3 = 2) with h3 | h3 | h3 <;>
        simp [pow_two, Int.mul_emod, h3] at this ⊢
    obtain ⟨u', rfl⟩ : ∃ u', u = 3 * u' := ⟨u / 3, by omega⟩
    have hvw : (v ^ 2 + w ^ 2) % 3 = 0 := by
      have : 9 * (3 * u' ^ 2 + v ^ 2 + w ^ 2) = 3 * (9 ^ k * 9 * (3 * m + 2)) := by
        rw [← h]; ring
      have : 3 * u' ^ 2 + v ^ 2 + w ^ 2 = 9 ^ k * 3 * (3 * m + 2) := by linarith
      have : (3 * u' ^ 2 + v ^ 2 + w ^ 2) % 3 = 0 := by rw [this]; simp [Int.mul_emod]
      omega
    have hv : v % 3 = 0 ∧ w % 3 = 0 := by
      rcases (by omega : v % 3 = 0 ∨ v % 3 = 1 ∨ v % 3 = 2) with h3 | h3 | h3 <;>
        rcases (by omega : w % 3 = 0 ∨ w % 3 = 1 ∨ w % 3 = 2) with h4 | h4 | h4 <;>
        simp [pow_two, Int.add_emod, Int.mul_emod, h3, h4] at hvw ⊢
    obtain ⟨v', rfl⟩ : ∃ v', v = 3 * v' := ⟨v / 3, by omega⟩
    obtain ⟨w', rfl⟩ : ∃ w', w = 3 * w' := ⟨w / 3, by omega⟩
    apply ih u' v' w' m hm
    have : 9 * (u' ^ 2 + 3 * v' ^ 2 + 3 * w' ^ 2) = 9 * (9 ^ k * (3 * m + 2)) := by
      rw [show (9 : ℤ) * (9 ^ k * (3 * m + 2)) = 9 ^ k * 9 * (3 * m + 2) by ring, ← h]; ring
    linarith

/-- **Item 32: the case (b) family.** For odd `c ≥ 13` put `n = (3c² - 23)/4`. Then `4n = 3c² - 23`,
`h₀ = 3c` is the least `h ≥ 0` with `h² ≥ 12n - 3`, `D₀ = h₀² - 12n + 3 = 72`, and no integers
`t, a, b` satisfy `h₀² - 12n + 3 = 3t² + 4(a² + ab + b²)`. -/
theorem case_b_family (c : ℤ) (hc : 13 ≤ c) (hodd : c % 2 = 1) :
    let n := (3 * c ^ 2 - 23) / 4
    4 * n = 3 * c ^ 2 - 23 ∧ (3 * c - 1) ^ 2 < 12 * n - 3 ∧ 12 * n - 3 ≤ (3 * c) ^ 2 ∧
      (3 * c) ^ 2 - 12 * n + 3 = 72 ∧ 72 = 9 ^ 1 * (3 * 2 + 2) ∧
      ∀ t a b : ℤ, (3 * c) ^ 2 - 12 * n + 3 ≠ 3 * t ^ 2 + 4 * (a ^ 2 + a * b + b ^ 2) := by
  intro n
  have h4 : 4 * n = 3 * c ^ 2 - 23 := by
    obtain ⟨k, rfl⟩ : ∃ k, c = 2 * k + 1 := ⟨c / 2, by omega⟩
    have : 3 * (2 * k + 1) ^ 2 - 23 = 4 * (3 * k ^ 2 + 3 * k - 5) := by ring
    simp only [n, this]
    omega
  have h12 : 12 * n = 9 * c ^ 2 - 69 := by linarith
  refine ⟨h4, by nlinarith, by nlinarith, by nlinarith, by norm_num, ?_⟩
  intro t a b heq
  have h72 : (2 * a + b) ^ 2 + 3 * b ^ 2 + 3 * t ^ 2 = 9 ^ 1 * (3 * 2 + 2) := by
    nlinarith [heq]
  exact dickson_necessity 1 (2 * a + b) b t 2 (by norm_num) h72

end DiscreteGeometry
