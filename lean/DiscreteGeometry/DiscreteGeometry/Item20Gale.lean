import Mathlib

/-! Signing and ordering in corank two. Positions are zero based. -/
noncomputable section
namespace DiscreteGeometry.Gale
open Matrix
variable {d : ℕ}

def orient (x y : ℝ) : ℝ := if x < 0 ∨ (x = 0 ∧ y < 0) then -1 else 1

lemma oriented (x y : ℝ) :
    0 ≤ orient x y * x ∧ (orient x y * x = 0 → 0 ≤ orient x y * y) := by
  unfold orient
  split <;> constructor <;> simp_all <;> grind

def slope (x y : ℝ) : WithTop ℝ := if x = 0 then ⊤ else ↑(y / x)

lemma cross {a b c e : ℝ} (ha : 0 ≤ a) (_hb : a = 0 → 0 ≤ b)
    (hc : 0 ≤ c) (he : c = 0 → 0 ≤ e) (h : slope a b ≤ slope c e) :
    0 ≤ a*e - b*c := by
  by_cases h0 : c = 0
  · simpa [h0] using mul_nonneg ha (he h0)
  by_cases h1 : a = 0
  · simp [slope, h1, h0] at h
  simp [slope, h0, h1] at h
  have := (div_le_div_iff₀ (lt_of_le_of_ne ha (Ne.symm h1))
    (lt_of_le_of_ne hc (Ne.symm h0))).mp h
  linarith

theorem plane (x y : Fin d → ℝ) :
    ∃ (p : Equiv.Perm (Fin d)) (s : Fin d → ℝ), (∀ i, s i ^ 2 = 1) ∧
    ∀ i j, i < j → 0 ≤ (s i*x (p i))*(s j*y (p j)) - (s i*y (p i))*(s j*x (p j)) := by
  let t i := orient (x i) (y i)
  let k i := slope (t i * x i) (t i * y i)
  let p := Tuple.sort k
  refine ⟨p, t ∘ p, ?_, fun i j hij => ?_⟩
  · intro i
    simp only [Function.comp_apply, t, orient]
    split <;> norm_num
  · exact cross (oriented _ _).1 (oriented _ _).2 (oriented _ _).1 (oriented _ _).2
      (Tuple.monotone_sort k hij.le)

abbrev Idx (n : ℕ) := Fin (n+2)
abbrev Sq (n : ℕ) := Matrix (Idx n) (Idx n) ℝ

def topRows (x y : Idx d → ℝ) : Sq d :=
  of fun i j => if i.val = 0 then x j else if i.val = 1 then y j else if i = j then 1 else 0

lemma top_det (x y : Idx d → ℝ) :
    (topRows x y).det = x 0 * y 1 - x 1 * y 0 := by
  induction d with
  | zero => rw [det_fin_two]; simp [topRows]
  | succ n ih =>
    rw [det_succ_row _ (Fin.last _), Finset.sum_eq_single (Fin.last _)]
    · have ht : (topRows x y).submatrix (Fin.last _).succAbove (Fin.last _).succAbove =
          topRows (x ∘ Fin.castSucc) (y ∘ Fin.castSucc) := by
        ext i j
        simp [topRows]
      rw [ht, ih]
      simp [topRows, ← two_mul, pow_mul, Fin.castSucc_one]
    · intro j _ hj
      simp [topRows, Ne.symm hj]
    · simp

def minor (A : Matrix (Fin d) (Idx d) ℝ) (i : Idx d) (j : Fin (d+1)) : ℝ :=
  (A.submatrix id (i.succAbove ∘ j.succAbove)).det

def baseRows (M : Sq d) : Matrix (Fin d) (Idx d) ℝ :=
  M.submatrix (fun k => k.succ.succ) id

lemma expand (M : Sq d) (i : Idx d) (j : Fin (d+1)) (h : i < j.succ)
    (u : ∀ k, M 0 k = if i = k then 1 else 0)
    (v : ∀ k, M 1 k = if j.succ = k then 1 else 0) :
    M.det = (-1 : ℝ)^i.val * (-1 : ℝ)^j.val * minor (baseRows M) i j := by
  rw [det_succ_row_zero, Finset.sum_eq_single i]
  · rw [u, ite_eq_left rfl, mul_one, det_succ_row_zero, Finset.sum_eq_single j]
    · simp only [submatrix_apply, Fin.succ_zero_eq_one, v, Fin.succAbove_of_lt_succ _ _ h,
        ite_true, mul_one, mul_assoc]
      rfl
    · intro k _ hk
      have hn : j.succ ≠ i.succAbove k := by
        rw [← Fin.succAbove_of_lt_succ _ _ h]
        exact fun he => hk (Fin.succAbove_right_injective he.symm)
      simp [v, hn]
    · simp
  · intro k _ hk
    simp [u, Ne.symm hk]
  · simp

def signedCols {n : ℕ} (M : Matrix (Fin d) (Fin n) ℝ) (p : Equiv.Perm (Fin n))
    (s : Fin n → ℝ) : Matrix (Fin d) (Fin n) ℝ :=
  of fun i j => s j * M i (p j)

def dual (M : Sq d) (p : Equiv.Perm (Idx d)) (s : Idx d → ℝ) (i k : Idx d) :=
  s i * M⁻¹ (p i) k

lemma select_row (M : Sq d) (hM : M.det ≠ 0) (p : Equiv.Perm (Idx d))
    (s : Idx d → ℝ) (hs : ∀ k, s k ^ 2 = 1) (i j : Idx d) :
    ∑ k, dual M p s i k * signedCols M p s k j = if i = j then 1 else 0 := by
  have ht : ∑ k, dual M p s i k * signedCols M p s k j =
      s i * s j * (M⁻¹ * M) (p i) (p j) := by
    rw [Matrix.mul_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    simp only [dual, signedCols, of_apply]
    ring
  rw [ht, nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hM), Matrix.one_apply]
  simp only [p.injective.eq_iff]
  split
  · subst j
    rw [← sq, hs, one_mul]
  · simp

lemma complementary (M : Sq d) (hM : M.det ≠ 0) (p : Equiv.Perm (Idx d))
    (s : Idx d → ℝ) (hs : ∀ k, s k ^ 2 = 1) (i : Idx d) (j : Fin (d+1)) (h : i < j.succ) :
    (dual M p s i 0 * dual M p s j.succ 1 - dual M p s i 1 * dual M p s j.succ 0) *
      (signedCols M p s).det =
      (-1 : ℝ)^i.val * (-1 : ℝ)^j.val * minor (signedCols (baseRows M) p s) i j := by
  let B := topRows (dual M p s i) (dual M p s j.succ)
  let N := signedCols M p s
  have h0 : ∀ k, (B * N) 0 k = if i = k then 1 else 0 := by
    intro k
    simpa [Matrix.mul_apply, B, topRows, N] using select_row M hM p s hs i k
  have h1 : ∀ k, (B * N) 1 k = if j.succ = k then 1 else 0 := by
    intro k
    simpa [Matrix.mul_apply, B, topRows, N] using select_row M hM p s hs j.succ k
  have he : baseRows (B * N) = signedCols (baseRows M) p s := by
    ext a b
    simp [baseRows, B, N, Matrix.mul_apply, topRows, signedCols]
  have H := expand (B * N) i j h h0 h1
  rw [det_mul, he] at H
  unfold B at H
  rw [top_det] at H
  exact H

lemma no_completion (A : Matrix (Fin d) (Idx d) ℝ)
    (h : ¬ ∃ M : Sq d, baseRows M = A ∧ M.det ≠ 0)
    (i : Idx d) (j : Fin (d+1)) (hij : i < j.succ) : minor A i j = 0 := by
  let M : Sq d := of (Fin.cons (fun k => if i = k then (1:ℝ) else 0)
    (Fin.cons (fun k => if j.succ = k then (1:ℝ) else 0) (fun k => A k)))
  have he : baseRows M = A := by ext a b; simp [M, baseRows]
  have hz : M.det = 0 := by by_contra hn; exact h ⟨M,he,hn⟩
  rw [expand M i j hij (by intro k; rfl) (by intro k; rfl), he] at hz
  exact (mul_eq_zero.mp hz).resolve_left (by simp)

def twist (s : Idx d → ℝ) (i : Idx d) := (-1 : ℝ)^i.val * s i

lemma twist_sq (s : Idx d → ℝ) (hs : ∀ i, s i ^ 2 = 1) (i : Idx d) :
    twist s i ^ 2 = 1 := by
  rw [twist, mul_pow, hs, ← pow_mul, mul_comm i.val, pow_mul]
  norm_num

theorem sign_order (A : Matrix (Fin d) (Idx d) ℝ) :
    ∃ (p : Equiv.Perm (Idx d)) (s : Idx d → ℝ) (c : ℝ),
    (∀ i, s i ^ 2 = 1) ∧ c ^ 2 = 1 ∧
    ∀ (i : Idx d) (j : Fin (d+1)), i < j.succ → 0 ≤ c * minor (signedCols A p s) i j := by
  by_cases h : ∃ M : Sq d, baseRows M = A ∧ M.det ≠ 0
  · obtain ⟨M, rfl, hm⟩ := h
    obtain ⟨p, s, hs, ho⟩ := plane (fun k => M⁻¹ k 0) (fun k => M⁻¹ k 1)
    let D := (signedCols M p (twist s)).det
    let c : ℝ := if D ≤ 0 then 1 else -1
    have hc : 0 ≤ -c * D := by unfold c; split <;> linarith
    refine ⟨p, twist s, c, twist_sq s hs, by unfold c; split <;> norm_num, ?_⟩
    intro i j hij
    have he := complementary M hm p (twist s) (twist_sq s hs) i j hij
    let X := s i * M⁻¹ (p i) 0 * (s j.succ * M⁻¹ (p j.succ) 1) -
      s i * M⁻¹ (p i) 1 * (s j.succ * M⁻¹ (p j.succ) 0)
    have hx : 0 ≤ X := ho i j.succ hij
    have eq : minor (signedCols (baseRows M) p (twist s)) i j = -D * X := by
      apply mul_left_cancel₀ (show (-1:ℝ)^i.val * (-1:ℝ)^j.val ≠ 0 by simp)
      rw [← he]
      simp only [dual, twist, Fin.val_succ, pow_succ, D, X]
      ring
    rw [eq, show c * (-D * X) = -c * D * X by ring]
    exact mul_nonneg hc hx
  · refine ⟨Equiv.refl _, fun _ => 1, 1, by simp, by simp, ?_⟩
    intro i j hij
    have he : signedCols A (Equiv.refl _) (fun _ => 1) = A := by ext; simp [signedCols]
    rw [he, no_completion A h i j hij]
    simp

/-- The six columns occur in three pairs related by a cyclic coordinate shift. -/
def six : Fin 6 → ℤ × ℤ × ℤ :=
  ![(0,1,2), (0,-1,2), (1,2,0), (-1,2,0), (2,0,1), (2,0,-1)]

def triple (i j k : Fin 6) : ℤ :=
  let (a,b,c) := six i
  let (p,q,r) := six j
  let (u,v,w) := six k
  a*(q*w-r*v) - b*(p*w-r*u) + c*(p*v-q*u)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem obstruction : ∀ i j : Fin 6, i ≠ j →
    (∃ k l : Fin 6, 0 < triple i k l * triple j k l) ∧
    (∃ k l : Fin 6, triple i k l * triple j k l < 0) := by
  decide +kernel

end DiscreteGeometry.Gale
