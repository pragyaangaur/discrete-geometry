import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

open Finset
namespace FiniteGeometry.WindowPlotkin

variable {C A : Type*} [Fintype C] [Fintype A] [DecidableEq A]

def fiber (f : C → A) (a : A) : ℕ :=
  (univ.filter (fun x => f x = a)).card

theorem fiber_sum (f : C → A) : ∑ a : A, fiber f a = Fintype.card C := by
  classical
  have hf : ∀ a : A, fiber f a = ∑ x : C, if f x = a then 1 else 0 := by
    intro a
    simp [fiber, sum_boole]
  simp only [hf]
  rw [sum_comm]
  simp

theorem agreement_sum (f : C → A) :
    (∑ x : C, ∑ y : C, if f x = f y then 1 else 0 : ℕ) =
      ∑ a : A, fiber f a ^ 2 := by
  classical
  have hf : ∀ a : A, fiber f a = ∑ x : C, if f x = a then 1 else 0 := by
    intro a
    simp [fiber, sum_boole]
  calc
    _ = ∑ x : C, ∑ y : C, ∑ a : A,
      (if f x = a then 1 else 0) * (if f y = a then 1 else 0) := by
        apply sum_congr rfl
        intro x hx
        apply sum_congr rfl
        intro y hy
        simp [sum_ite_eq', eq_comm]
    _ = ∑ a : A, ∑ x : C, ∑ y : C,
      (if f x = a then 1 else 0) * (if f y = a then 1 else 0) := by
        rw [sum_comm]
        conv_lhs => enter [2, y]; rw [sum_comm]
        rw [sum_comm]
        apply sum_congr rfl
        intro a ha
        rw [sum_comm]
    _ = _ := by
      apply sum_congr rfl
      intro a ha
      simp only [hf, pow_two, sum_mul, mul_sum]
      rw [sum_comm]

theorem agreement_bound (f : C → A) :
    Fintype.card C ^ 2 ≤ Fintype.card A *
      (∑ x : C, ∑ y : C, if f x = f y then 1 else 0 : ℕ) := by
  rw [agreement_sum, ← fiber_sum f]
  have h := sum_mul_sq_le_sq_mul_sq (R := ℕ) (univ : Finset A)
    (fun a => (1 : ℕ)) (fiber f)
  simpa using h


variable {I : Type*} [Fintype I]

def distance (w : C → I → A) (x y : C) : ℕ :=
  ∑ i : I, if w x i = w y i then 0 else 1

theorem coordinate_bound (f : C → A) :
    Fintype.card A * (∑ x : C, ∑ y : C, if f x = f y then 0 else 1 : ℕ)
      + Fintype.card C ^ 2 ≤ Fintype.card A * Fintype.card C ^ 2 := by
  have he : (∑ x : C, ∑ y : C, if f x = f y then 0 else 1 : ℕ) +
      (∑ x : C, ∑ y : C, if f x = f y then 1 else 0 : ℕ) =
      Fintype.card C ^ 2 := by
    rw [← sum_add_distrib]
    simp_rw [← sum_add_distrib]
    have h : ∀ x y : C, (if f x = f y then 0 else 1 : ℕ) +
        (if f x = f y then 1 else 0) = 1 := by
      intro x y
      split <;> simp_all
    simp [h, pow_two]
  calc
    _ ≤ Fintype.card A * (∑ x : C, ∑ y : C, if f x = f y then 0 else 1 : ℕ) +
        Fintype.card A * (∑ x : C, ∑ y : C, if f x = f y then 1 else 0 : ℕ) :=
      Nat.add_le_add_left (agreement_bound f) _
    _ = _ := by rw [← Nat.mul_add, he]

theorem plotkin [DecidableEq C] (w : C → I → A) (d : ℕ)
    (h : ∀ x y, x ≠ y → d ≤ distance w x y) :
    Fintype.card A * (Fintype.card C * (Fintype.card C - 1) * d) +
        Fintype.card I * Fintype.card C ^ 2 ≤
      Fintype.card I * (Fintype.card A * Fintype.card C ^ 2) := by
  have hl : Fintype.card C * (Fintype.card C - 1) * d ≤
      ∑ x : C, ∑ y : C, distance w x y := by
    have hr : ∀ x : C, (Fintype.card C - 1) * d ≤ ∑ y : C, distance w x y := by
      intro x
      have hc : (univ.erase x).card = Fintype.card C - 1 := by simp
      rw [← hc]
      have hconst : (∑ _y ∈ univ.erase x, d) = (univ.erase x).card * d := by simp
      rw [← hconst]
      apply le_trans (sum_le_sum (fun y hy => h x y (Ne.symm (mem_erase.mp hy).1)))
      exact sum_le_sum_of_subset (erase_subset _ _)
    simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using
      (sum_le_sum (s := (univ : Finset C)) (fun x _ => hr x))
  have hs : (∑ x : C, ∑ y : C, distance w x y) =
      ∑ i : I, ∑ x : C, ∑ y : C, if w x i = w y i then 0 else 1 := by
    simp only [distance]
    rw [sum_comm]
    conv_lhs => enter [2, y]; rw [sum_comm]
    rw [sum_comm]
    apply sum_congr rfl
    intro i hi
    rw [sum_comm]
  have hu := sum_le_sum (s := (univ : Finset I))
    (fun i _ => coordinate_bound (fun x => w x i))
  rw [sum_add_distrib, ← mul_sum, sum_const, sum_const] at hu
  simp only [card_univ, nsmul_eq_mul] at hu
  rw [hs] at hl
  exact le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hl) _) hu


/-- Each coordinate is read through a cyclic window of length b. -/
def cyclicWindows {n b : ℕ} [NeZero n] (c : C → Fin n → A) :
    C → Fin n → (Fin b → A) :=
  fun x i j => c x (i + Fin.ofNat n j.val)

theorem cyclic_plotkin [DecidableEq C] {n b : ℕ} [NeZero n]
    (c : C → Fin n → A) (d : ℕ)
    (h : ∀ x y, x ≠ y → d ≤ distance (cyclicWindows (b := b) c) x y) :
    Fintype.card A ^ b * (Fintype.card C * (Fintype.card C - 1) * d) +
        n * Fintype.card C ^ 2 ≤
      n * (Fintype.card A ^ b * Fintype.card C ^ 2) := by
  classical
  simpa using plotkin (cyclicWindows (b := b) c) d h

theorem pair_length_lower [DecidableEq C] {n q : ℕ} [NeZero n]
    (c : C → Fin n → A) (d : ℕ) (hq : 2 ≤ q)
    (ha : Fintype.card A = q) (hc : Fintype.card C = q ^ 3)
    (h : ∀ x y, x ≠ y → d ≤ distance (cyclicWindows (b := 2) c) x y) :
    d * (q ^ 2 + q + 1) ≤ n * (q ^ 2 + q) := by
  have hp := cyclic_plotkin (b := 2) c d h
  rw [ha, hc] at hp
  have hqpos : 0 < q := by omega
  have hfactor : q ^ 3 - 1 = (q - 1) * (q ^ 2 + q + 1) := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
    simp only [Nat.succ_sub_one]
    rw [Nat.sub_eq_iff_eq_add (by exact Nat.succ_le_of_lt (pow_pos (Nat.succ_pos _) _) : 1 ≤ (r + 1) ^ 3)]
    simp only [Nat.succ_eq_add_one]
    ring
  have hq3pos : 0 < q ^ 3 := by positivity
  have hq2pos : 0 < q ^ 2 := by positivity
  have hm : q ^ 3 * (q ^ 2 * ((q ^ 3 - 1) * d) + n * q ^ 3) ≤
      q ^ 3 * (n * (q ^ 2 * q ^ 3)) := by
    convert hp using 1 <;> ring
  have hm' := Nat.le_of_mul_le_mul_left hm hq3pos
  rw [hfactor] at hm'
  have hq2 : q ^ 2 - 1 = (q - 1) * (q + 1) := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
    simp only [Nat.succ_sub_one]
    rw [Nat.sub_eq_iff_eq_add (by exact Nat.succ_le_of_lt (pow_pos (Nat.succ_pos _) _) : 1 ≤ (r + 1) ^ 2)]
    simp only [Nat.succ_eq_add_one]
    ring
  have he : q ^ 2 = 1 + (q - 1) * (q + 1) := by omega
  have hr : n * (q ^ 2 * q ^ 3) = n * q ^ 3 +
      (q ^ 2 * (q - 1)) * (n * (q ^ 2 + q)) := by
    calc
      _ = n * q ^ 3 * q ^ 2 := by ring
      _ = n * q ^ 3 * (1 + (q - 1) * (q + 1)) :=
        congrArg (fun x => n * q ^ 3 * x) he
      _ = _ := by ring
  rw [hr] at hm'
  have hh : (q ^ 2 * (q - 1)) * (d * (q ^ 2 + q + 1)) ≤
      (q ^ 2 * (q - 1)) * (n * (q ^ 2 + q)) := by
    have hel : q ^ 2 * ((q - 1) * (q ^ 2 + q + 1) * d) =
        (q ^ 2 * (q - 1)) * (d * (q ^ 2 + q + 1)) := by ring
    rw [hel] at hm'
    omega
  exact Nat.le_of_mul_le_mul_left hh (Nat.mul_pos hq2pos (by omega))

end FiniteGeometry.WindowPlotkin
