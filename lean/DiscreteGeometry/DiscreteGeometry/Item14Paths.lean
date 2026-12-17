import Mathlib.Tactic

/-! Class counts and the word argument for bimonotone equality paths.
L i, R i denote occurrences of the mixed letter in the left and right
slots of pair i, starting with pair 0. The geometric deletion lemmas
are hypotheses. -/
namespace DiscreteGeometry.Paths

theorem ceiling (a b c : ℤ) (size : 20 ≤ a+b+c)
    (gap : (a+b+c)^2 - 4 ≤ 3*(a*b+a*c+b*c)) :
    2*a < a+b+c-3 := by
  by_contra! h
  have hm : 5 ≤ 2*a-b-c := by omega
  nlinarith [sq_nonneg (b-c), mul_self_le_mul_self (by norm_num : (0:ℤ) ≤ 5) hm]

theorem parity (m i j : ℕ) (hi : i ≤ m) (hj : j ≤ m)
    (odd : i % 2 = 1) (even : j % 2 = 0) (ord : i < j)
    (rev : (m+1-j) % 2 = 0 → (m+1-i) % 2 = 1 → m+1-i < m+1-j) :
    m % 2 = 0 := by omega

theorem blocks (L R : ℕ → Prop) (n p q : ℕ)
    (hp : L p) (hq : R q) (hn : q < n)
    (last : ∀ i, L i → i ≤ p) (first : ∀ i, R i → q ≤ i)
    (ord : ∀ i j, L i → R j → i < j)
    (trimLeft : ∀ i j k, i ≤ j → L j → R k → L i ∨ R i)
    (trimRight : ∀ i j k, j ≤ i → i < n → L k → R j → L i ∨ R i) :
    p < q ∧ ∀ i, i < n → (L i ↔ i ≤ p) ∧ (R i ↔ q ≤ i) := by
  have h := ord p q hp hq
  refine ⟨h, fun i hi => ⟨⟨last i, ?_⟩, ⟨first i, ?_⟩⟩⟩
  · intro hip
    exact (trimLeft i p q hip hp hq).resolve_right (fun hr => by
      have := first i hr
      omega)
  · intro hqi
    exact (trimRight i q p hqi hi hp hq).resolve_left (fun hl => by
      have := last i hl
      omega)

theorem tripod (u v w k : ℤ)
    (h : 2*k < u+v+w-3) : ¬ (u-1 + (v-1) + (w-1) ≤ 2*k) := by omega

end DiscreteGeometry.Paths
