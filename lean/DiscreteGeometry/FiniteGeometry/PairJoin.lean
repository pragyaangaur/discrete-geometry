import FiniteGeometry.PairCodes

open Finset
namespace FiniteGeometry.PairJoin
open WindowPlotkin

variable {C A : Type*}
variable {m n : ℕ} [NeZero m] [NeZero n] [NeZero (m+n)]

def join (c : C → Fin m → A) (e : C → Fin n → A) : C → Fin (m+n) → A :=
  fun x => Fin.append (c x) (e x)

theorem left_window (c : C → Fin m → A) (e : C → Fin n → A)
    (hm : 2 ≤ m) (hn : 2 ≤ n) (h : ∀ x, c x 0 = e x 0)
    (x : C) (i : Fin m) :
    cyclicWindows (b := 2) (join c e) x (i.castAdd n) =
      cyclicWindows (b := 2) c x i := by
  funext j
  fin_cases j
  · simp [cyclicWindows, join]
  · simp only [cyclicWindows, join]
    by_cases hi : i.val + 1 < m
    · have he : i.castAdd n + Fin.ofNat (m+n) 1 =
          (i + Fin.ofNat m 1).castAdd n := by
        apply Fin.ext
        simp only [Fin.val_add, Fin.val_castAdd, Fin.val_ofNat]
        rw [Nat.mod_eq_of_lt (by omega : 1 < m+n), Nat.mod_eq_of_lt (by omega : 1 < m)]
        rw [Nat.mod_eq_of_lt (by omega : i.val+1 < m+n), Nat.mod_eq_of_lt hi]
      change Fin.append (c x) (e x) (i.castAdd n + Fin.ofNat (m+n) 1) = c x (i + Fin.ofNat m 1)
      rw [he, Fin.append_left]
    · have hi' : i.val+1 = m := by omega
      have he : i.castAdd n + Fin.ofNat (m+n) 1 = Fin.natAdd m (0 : Fin n) := by
        apply Fin.ext
        simp only [Fin.val_add, Fin.val_castAdd, Fin.val_ofNat, Fin.val_natAdd, Fin.val_zero]
        rw [Nat.mod_eq_of_lt (by omega : 1 < m+n), hi', Nat.mod_eq_of_lt (by omega : m < m+n)]
        omega
      have hz : i + Fin.ofNat m 1 = 0 := by
        apply Fin.ext
        simp only [Fin.val_add, Fin.val_ofNat, Fin.val_zero]
        rw [Nat.mod_eq_of_lt (by omega : 1 < m), hi', Nat.mod_self]
      change Fin.append (c x) (e x) (i.castAdd n + Fin.ofNat (m+n) 1) = c x (i + Fin.ofNat m 1)
      rw [he, Fin.append_right, hz, h]

theorem right_window (c : C → Fin m → A) (e : C → Fin n → A)
    (hm : 2 ≤ m) (hn : 2 ≤ n) (h : ∀ x, c x 0 = e x 0)
    (x : C) (i : Fin n) :
    cyclicWindows (b := 2) (join c e) x (Fin.natAdd m i) =
      cyclicWindows (b := 2) e x i := by
  funext j
  fin_cases j
  · simp [cyclicWindows, join]
  · simp only [cyclicWindows, join]
    by_cases hi : i.val + 1 < n
    · have he : Fin.natAdd m i + Fin.ofNat (m+n) 1 =
          Fin.natAdd m (i + Fin.ofNat n 1) := by
        apply Fin.ext
        simp only [Fin.val_add, Fin.val_natAdd, Fin.val_ofNat]
        rw [Nat.mod_eq_of_lt (by omega : 1 < m+n), Nat.mod_eq_of_lt (by omega : 1 < n)]
        rw [Nat.mod_eq_of_lt (by omega : m+i.val+1 < m+n), Nat.mod_eq_of_lt hi]
        omega
      change Fin.append (c x) (e x) (Fin.natAdd m i + Fin.ofNat (m+n) 1) = e x (i + Fin.ofNat n 1)
      rw [he, Fin.append_right]
    · have hi' : i.val+1 = n := by omega
      have he : Fin.natAdd m i + Fin.ofNat (m+n) 1 = (0 : Fin m).castAdd n := by
        apply Fin.ext
        simp only [Fin.val_add, Fin.val_natAdd, Fin.val_ofNat, Fin.val_castAdd, Fin.val_zero]
        rw [Nat.mod_eq_of_lt (by omega : 1 < m+n)]
        rw [show m+i.val+1 = m+n by omega, Nat.mod_self]
      have hz : i + Fin.ofNat n 1 = 0 := by
        apply Fin.ext
        simp only [Fin.val_add, Fin.val_ofNat, Fin.val_zero]
        rw [Nat.mod_eq_of_lt (by omega : 1 < n), hi', Nat.mod_self]
      change Fin.append (c x) (e x) (Fin.natAdd m i + Fin.ofNat (m+n) 1) = e x (i + Fin.ofNat n 1)
      rw [he, Fin.append_left, hz, h]

variable [DecidableEq A]

theorem join_distance (c : C → Fin m → A) (e : C → Fin n → A)
    (hm : 2 ≤ m) (hn : 2 ≤ n) (h : ∀ x, c x 0 = e x 0)
    (x y : C) :
    distance (cyclicWindows (b := 2) (join c e)) x y =
      distance (cyclicWindows (b := 2) c) x y +
      distance (cyclicWindows (b := 2) e) x y := by
  unfold distance
  rw [Fin.sum_univ_add]
  simp only [left_window c e hm hn h, right_window c e hm hn h]


open PairCodes

/-- Normalize a nonzero first column by an injective change of message coordinates. -/
theorem normalize_column {q : ℕ} [Fact (Nat.Prime q)] (v : Triple q) (hv : v ≠ 0) :
    ∃ f : Triple q → Triple q, Function.Injective f ∧ ∀ x, dot (f x) v = x.1 := by
  by_cases h1 : v.1 ≠ 0
  · let f : Triple q → Triple q := fun x =>
      ((x.1 - x.2.1*v.2.1 - x.2.2*v.2.2) / v.1, x.2.1, x.2.2)
    have hf : ∀ x, dot (f x) v = x.1 := by
      intro x
      simp [f, dot, div_mul_cancel₀ _ h1]
      ring
    refine ⟨f, ?_, hf⟩
    intro x y he
    have hfirst : x.1 = y.1 := by
      rw [← hf x, ← hf y, he]
    have hsecond := congrArg (fun a : Triple q => a.2) he
    change x.2 = y.2 at hsecond
    exact Prod.ext hfirst hsecond
  · by_cases h2 : v.2.1 ≠ 0
    · let f : Triple q → Triple q := fun x =>
        (x.2.1, (x.1 - x.2.1*v.1 - x.2.2*v.2.2) / v.2.1, x.2.2)
      have hf : ∀ x, dot (f x) v = x.1 := by
        intro x
        simp only [f, dot, div_mul_cancel₀ _ h2]
        ring
      refine ⟨f, ?_, hf⟩
      intro x y he
      have hfirst : x.1 = y.1 := by rw [← hf x, ← hf y, he]
      have hsecond := congrArg (fun a : Triple q => a.1) he
      have hthird := congrArg (fun a : Triple q => a.2.2) he
      change x.2.1 = y.2.1 at hsecond
      change x.2.2 = y.2.2 at hthird
      exact Prod.ext hfirst (Prod.ext hsecond hthird)
    · have h3 : v.2.2 ≠ 0 := by
        intro h
        apply hv
        exact Prod.ext (not_ne_iff.mp h1) (Prod.ext (not_ne_iff.mp h2) h)
      let f : Triple q → Triple q := fun x =>
        (x.2.1, x.2.2, (x.1-x.2.1*v.1-x.2.2*v.2.1)/v.2.2)
      have hf : ∀ x, dot (f x) v = x.1 := by
        intro x
        simp only [f, dot, div_mul_cancel₀ _ h3]
        ring
      refine ⟨f, ?_, hf⟩
      intro x y he
      have hfirst : x.1 = y.1 := by rw [← hf x, ← hf y, he]
      have hsecond := congrArg (fun a : Triple q => a.1) he
      have hthird := congrArg (fun a : Triple q => a.2.1) he
      change x.2.1 = y.2.1 at hsecond
      change x.2.2 = y.2.2 at hthird
      exact Prod.ext hfirst (Prod.ext hsecond hthird)

theorem normalize_code {q k : ℕ} [Fact (Nat.Prime q)] [NeZero q] [NeZero k]
    (g : Fin k → Triple q) (hg : g 0 ≠ 0) (d : ℕ)
    (h : ∀ x y : Triple q, x ≠ y →
      d ≤ distance (cyclicWindows (b := 2) (code g)) x y) :
    ∃ c : Triple q → Fin k → ZMod q,
      (∀ x, c x 0 = x.1) ∧ ∀ x y, x ≠ y →
      d ≤ distance (cyclicWindows (b := 2) c) x y := by
  obtain ⟨f, hf, he⟩ := normalize_column (g 0) hg
  refine ⟨fun x => code g (f x), he, ?_⟩
  intro x y hxy
  exact h (f x) (f y) (fun hEq => hxy (hf hEq))


/-- Indexed pair code with a common initial coordinate and positive length. -/
def Good (q n d : ℕ) : Prop :=
  ∃ hn : 2 ≤ n, letI : NeZero n := ⟨by omega⟩
    ∃ c : Triple q → Fin n → ZMod q,
      (∀ x, c x 0 = x.1) ∧ ∀ x y, x ≠ y →
      d ≤ distance (cyclicWindows (b := 2) c) x y

theorem good_join {q a b d e : ℕ} (ha : Good q a d) (hb : Good q b e) :
    Good q (a+b) (d+e) := by
  obtain ⟨ha, c, hc, hd⟩ := ha
  obtain ⟨hb, f, hf, he⟩ := hb
  have : NeZero a := ⟨by omega⟩
  have : NeZero b := ⟨by omega⟩
  have : NeZero (a+b) := ⟨by omega⟩
  refine ⟨by omega, join c f, ?_, ?_⟩
  · intro x
    have h0 : (0 : Fin (a+b)) = (0 : Fin a).castAdd b := by
      apply Fin.ext
      rfl
    rw [h0]
    exact (Fin.append_left (c x) (f x) 0).trans (hc x)
  · intro x y hxy
    rw [join_distance c f ha hb (fun z => (hc z).trans (hf z).symm)]
    exact Nat.add_le_add (hd x y hxy) (he x y hxy)

theorem good_of_matrix {q k : ℕ} [Fact (Nat.Prime q)] [NeZero q] [NeZero k]
    (g : Fin k → Triple q) (hk : 2 ≤ k) (hg : g 0 ≠ 0) (d : ℕ)
    (h : ∀ x y : Triple q, x ≠ y →
      d ≤ distance (cyclicWindows (b := 2) (code g)) x y) :
    Good q k d := ⟨hk, normalize_code g hg d h⟩


theorem good2_small (d : ℕ) (hd : 2 ≤ d) (hu : d ≤ 6) :
    Good 2 (d+1) d := by
  interval_cases d
  · exact good_of_matrix g2_3 (by decide) (by decide) 2 witness2_3
  · exact good_of_matrix g2_4 (by decide) (by decide) 3 witness2_4
  · exact good_of_matrix g2_5 (by decide) (by decide) 4 witness2_5
  · exact good_of_matrix g2_6 (by decide) (by decide) 5 witness2_6
  · exact good_of_matrix g2_7 (by decide) (by decide) 6 witness2_7

theorem good3_small (d : ℕ) (hd : 2 ≤ d) (hu : d ≤ 12) :
    Good 3 (d+1) d := by
  interval_cases d
  · exact good_of_matrix g3_3 (by decide) (by decide) 2 witness3_3
  · exact good_of_matrix g3_4 (by decide) (by decide) 3 witness3_4
  · exact good_of_matrix g3_5 (by decide) (by decide) 4 witness3_5
  · exact good_of_matrix g3_6 (by decide) (by decide) 5 witness3_6
  · exact good_of_matrix g3_7 (by decide) (by decide) 6 witness3_7
  · exact good_of_matrix g3_8 (by decide) (by decide) 7 witness3_8
  · exact good_of_matrix g3_9 (by decide) (by decide) 8 witness3_9
  · exact good_of_matrix g3_10 (by decide) (by decide) 9 witness3_10
  · exact good_of_matrix g3_11 (by decide) (by decide) 10 witness3_11
  · exact good_of_matrix g3_12 (by decide) (by decide) 11 witness3_12
  · exact good_of_matrix g3_13 (by decide) (by decide) 12 witness3_13

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

theorem good5_small (d : ℕ) (hd : 2 ≤ d) (hu : d ≤ 30) :
    Good 5 (d+1) d := by
  interval_cases d
  · exact good_of_matrix g5_3 (by decide) (by decide) 2 witness5_3
  · exact good_of_matrix g5_4 (by decide) (by decide) 3 witness5_4
  · exact good_of_matrix g5_5 (by decide) (by decide) 4 witness5_5
  · exact good_of_matrix g5_6 (by decide) (by decide) 5 witness5_6
  · exact good_of_matrix g5_7 (by decide) (by decide) 6 witness5_7
  · exact good_of_matrix g5_8 (by decide) (by decide) 7 witness5_8
  · exact good_of_matrix g5_9 (by decide) (by decide) 8 witness5_9
  · exact good_of_matrix g5_10 (by decide) (by decide) 9 witness5_10
  · exact good_of_matrix g5_11 (by decide) (by decide) 10 witness5_11
  · exact good_of_matrix g5_12 (by decide) (by decide) 11 witness5_12
  · exact good_of_matrix g5_13 (by decide) (by decide) 12 witness5_13
  · exact good_of_matrix g5_14 (by decide) (by decide) 13 witness5_14
  · exact good_of_matrix g5_15 (by decide) (by decide) 14 witness5_15
  · exact good_of_matrix g5_16 (by decide) (by decide) 15 witness5_16
  · exact good_of_matrix g5_17 (by decide) (by decide) 16 witness5_17
  · exact good_of_matrix g5_18 (by decide) (by decide) 17 witness5_18
  · exact good_of_matrix g5_19 (by decide) (by decide) 18 witness5_19
  · exact good_of_matrix g5_20 (by decide) (by decide) 19 witness5_20
  · exact good_of_matrix g5_21 (by decide) (by decide) 20 witness5_21
  · exact good_of_matrix g5_22 (by decide) (by decide) 21 witness5_22
  · exact good_of_matrix g5_23 (by decide) (by decide) 22 witness5_23
  · exact good_of_matrix g5_24 (by decide) (by decide) 23 witness5_24
  · exact good_of_matrix g5_25 (by decide) (by decide) 24 witness5_25
  · exact good_of_matrix g5_26 (by decide) (by decide) 25 witness5_26
  · exact good_of_matrix g5_27 (by decide) (by decide) 26 witness5_27
  · exact good_of_matrix g5_28 (by decide) (by decide) 27 witness5_28
  · exact good_of_matrix g5_29 (by decide) (by decide) 28 witness5_29
  · exact good_of_matrix g5_30 (by decide) (by decide) 29 witness5_30
  · exact good_of_matrix g5_31 (by decide) (by decide) 30 witness5_31


def optimalLength (D d : ℕ) : ℕ := d + (d+D-1)/D

theorem optimal_length_good {q D : ℕ} (hD : 3 ≤ D)
    (base : ∀ d, 2 ≤ d → d ≤ D → Good q (d+1) d) :
    ∀ d, 2 ≤ d → Good q (optimalLength D d) d := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro hd
    by_cases hsmall : d ≤ D
    · have hd1 : (d+D-1)/D = 1 := by
        apply (Nat.div_eq_iff (by omega : 0 < D)).mpr
        simp
        omega
      simpa [optimalLength, hd1] using base d hd hsmall
    · by_cases hspecial : d = D+1
      · subst d
        have hd2 : (D+1+D-1)/D = 2 := by
          rw [show D+1+D-1 = 2*D by omega]
          rw [Nat.mul_comm 2 D]
          exact Nat.mul_div_cancel_left 2 (by omega : 0 < D)
        have h := good_join (base 2 (by omega) (by omega))
          (base (D-1) (by omega) (by omega))
        simp only [optimalLength, hd2]
        convert h using 1 <;> omega
      · have hr : 2 ≤ d-D := by omega
        have h := good_join (ih (d-D) (by omega) hr) (base D (by omega) le_rfl)
        have he : d+D-1 = ((d-D)+D-1)+D := by omega
        have hh : (d+D-1)/D = ((d-D)+D-1)/D + 1 := by
          rw [he, Nat.add_div_right _ (by omega)]
        simp only [optimalLength] at h ⊢
        rw [hh]
        convert h using 1 <;> omega

theorem binary_all_lengths (d : ℕ) (hd : 2 ≤ d) :
    Good 2 (optimalLength 6 d) d :=
  optimal_length_good (by decide) good2_small d hd

theorem ternary_all_lengths (d : ℕ) (hd : 2 ≤ d) :
    Good 3 (optimalLength 12 d) d :=
  optimal_length_good (by decide) good3_small d hd

theorem quinary_all_lengths (d : ℕ) (hd : 2 ≤ d) :
    Good 5 (optimalLength 30 d) d :=
  optimal_length_good (by decide) good5_small d hd


theorem optimal_length_lower {C A : Type*} [Fintype C] [Fintype A]
    [DecidableEq C] [DecidableEq A] {k q d : ℕ} [NeZero k]
    (c : C → Fin k → A) (hq : 2 ≤ q)
    (ha : Fintype.card A = q) (hc : Fintype.card C = q ^ 3)
    (hd : 0 < d) (h : ∀ x y, x ≠ y →
      d ≤ distance (cyclicWindows (b := 2) c) x y) :
    optimalLength (q^2+q) d ≤ k := by
  have hb := pair_length_lower c d hq ha hc h
  have hk := length_ge_succ c hq ha hc hd h
  let D := q^2+q
  have hD : 0 < D := by dsimp [D]; positivity
  change d*(D+1) ≤ k*D at hb
  have he : k*D = d*D + (k-d)*D := by
    rw [← Nat.add_mul]
    congr 1
    omega
  have hl : d ≤ (k-d)*D := by
    rw [Nat.mul_add, Nat.mul_one, he] at hb
    omega
  have hceil : (d+D-1)/D ≤ k-d := by
    apply (Nat.div_le_iff_le_mul hD).mpr
    omega
  change d+(d+D-1)/D ≤ k
  omega

end FiniteGeometry.PairJoin
