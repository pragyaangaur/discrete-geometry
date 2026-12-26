import Mathlib.Tactic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open Finset
namespace FiniteGeometry.ScatteredPacking

variable {P L : Type*} [Fintype L] [DecidableEq P]

def count (lines : L → Finset P) (S : Finset P) (l : L) : ℕ :=
  (S ∩ lines l).card

theorem count_sum (lines : L → Finset P) (S : Finset P) (r : ℕ)
    (h : ∀ p : P, (∑ l : L, if p ∈ lines l then 1 else 0 : ℕ) = r) :
    ∑ l : L, count lines S l = S.card * r := by
  classical
  have hc : ∀ l, count lines S l = ∑ p ∈ S, if p ∈ lines l then 1 else 0 := by
    intro l
    rw [count, sum_boole]
    congr 1
  simp only [hc]
  rw [sum_comm]
  simp [h]

theorem cross_count (lines : L → Finset P) (S T : Finset P)
    (hdis : Disjoint S T)
    (h : ∀ p r : P, p ≠ r →
      (∑ l : L, if p ∈ lines l ∧ r ∈ lines l then 1 else 0 : ℕ) = 1) :
    ∑ l : L, count lines S l * count lines T l = S.card * T.card := by
  classical
  have hc : ∀ (A : Finset P) l, count lines A l = ∑ p ∈ A, if p ∈ lines l then 1 else 0 := by
    intro A l
    rw [count, sum_boole]
    congr 1
  simp only [hc, sum_mul, mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ p ∈ S, ∑ r ∈ T, ∑ l : L,
        (if p ∈ lines l then 1 else 0) * (if r ∈ lines l then 1 else 0) := by
          calc
            _ = ∑ r ∈ T, ∑ p ∈ S, ∑ l : L,
              (if p ∈ lines l then 1 else 0) * (if r ∈ lines l then 1 else 0) := by
                apply sum_congr rfl
                intro r hr
                rw [sum_comm]
            _ = _ := sum_comm
    _ = _ := by
      have he : ∀ p r : P, ∀ l : L,
          (if p ∈ lines l then 1 else 0 : ℕ) * (if r ∈ lines l then 1 else 0) =
          (if p ∈ lines l ∧ r ∈ lines l then 1 else 0) := by
        intro p r l
        by_cases hp : p ∈ lines l <;> by_cases hr : r ∈ lines l <;> simp [hp,hr]
      simp only [he]
      have hs : ∀ p ∈ S, (∑ r ∈ T, ∑ l : L,
          if p ∈ lines l ∧ r ∈ lines l then 1 else 0 : ℕ) = T.card := by
        intro p hp
        have ht : ∀ r ∈ T, (∑ l : L,
            if p ∈ lines l ∧ r ∈ lines l then 1 else 0 : ℕ) = 1 := by
          intro r hr
          apply h
          intro heq
          exact (Finset.disjoint_left.mp hdis hp) (heq.symm ▸ hr)
        rw [sum_congr rfl ht]
        simp
      rw [sum_congr rfl hs]
      simp

def A (q : ℕ) := q^4+q^2+1
def N (q : ℕ) := q^8+q^4+1
def M (q : ℕ) := (q+1)*A q

def heavy (q : ℕ) (lines : L → Finset P) (S : Finset P) (l : L) : ℕ :=
  if count lines S l = q^2+q+1 then 1 else 0

omit [Fintype L] in
theorem count_decomposition (q : ℕ) (lines : L → Finset P) (S : Finset P)
    (l : L) (h : count lines S l = q+1 ∨ count lines S l = q^2+q+1) :
    count lines S l = q+1+q^2*heavy q lines S l := by
  unfold heavy
  rcases h with h|h
  · rw [h]
    split <;> omega
  · rw [h, ite_eq_left rfl]
    ring

theorem heavy_sum (q : ℕ) (hq : 2 ≤ q) (lines : L → Finset P) (S : Finset P)
    (hN : Fintype.card L = N q) (hS : S.card = M q)
    (hr : ∀ p : P, (∑ l : L, if p ∈ lines l then 1 else 0 : ℕ) = q^4+1)
    (ht : ∀ l : L, count lines S l = q+1 ∨ count lines S l = q^2+q+1) :
    ∑ l : L, heavy q lines S l = M q := by
  have hs := count_sum lines S (q^4+1) hr
  rw [hS] at hs
  simp_rw [count_decomposition q lines S _ (ht _)] at hs
  rw [sum_add_distrib, ← mul_sum] at hs
  simp only [sum_const, card_univ, nsmul_eq_mul, hN] at hs
  have he : M q*(q^4+1) = N q*(q+1)+q^2*M q := by
    unfold M A N
    ring
  change N q*(q+1)+q^2*(∑ l : L, heavy q lines S l) = M q*(q^4+1) at hs
  rw [he] at hs
  have hh : q^2*(∑ l : L, heavy q lines S l) = q^2*M q := by omega
  exact Nat.eq_of_mul_eq_mul_left (by positivity) hh

theorem no_common_heavy (q : ℕ) (hq : 2 ≤ q) (lines : L → Finset P) (S T : Finset P)
    (hN : Fintype.card L = N q) (hS : S.card = M q) (hT : T.card = M q)
    (hr : ∀ p : P, (∑ l : L, if p ∈ lines l then 1 else 0 : ℕ) = q^4+1)
    (hu : ∀ p r : P, p ≠ r →
      (∑ l : L, if p ∈ lines l ∧ r ∈ lines l then 1 else 0 : ℕ) = 1)
    (htS : ∀ l : L, count lines S l = q+1 ∨ count lines S l = q^2+q+1)
    (htT : ∀ l : L, count lines T l = q+1 ∨ count lines T l = q^2+q+1)
    (hd : Disjoint S T) :
    ∀ l, heavy q lines S l * heavy q lines T l = 0 := by
  have hs := heavy_sum q hq lines S hN hS hr htS
  have ht := heavy_sum q hq lines T hN hT hr htT
  have hc := cross_count lines S T hd hu
  rw [hS,hT] at hc
  have he : ∀ l, count lines S l * count lines T l =
      (q+1)^2+(q+1)*q^2*heavy q lines S l+
      (q+1)*q^2*heavy q lines T l+q^4*(heavy q lines S l*heavy q lines T l) := by
    intro l
    rw [count_decomposition q lines S l (htS l), count_decomposition q lines T l (htT l)]
    ring
  simp_rw [he] at hc
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul,hN,hs,ht] at hc
  have hbase : N q*(q+1)^2+(q+1)*q^2*M q+(q+1)*q^2*M q = M q*M q := by
    unfold N M A
    ring
  change N q*(q+1)^2+(q+1)*q^2*M q+(q+1)*q^2*M q+q^4*(∑ l : L, heavy q lines S l*heavy q lines T l) = M q*M q at hc
  rw [hbase] at hc
  have hzero : q^4*(∑ l : L, heavy q lines S l*heavy q lines T l) = 0 := by omega
  have hp : q^4 ≠ 0 := by positivity
  have hz : (∑ l : L, heavy q lines S l*heavy q lines T l) = 0 :=
    (Nat.mul_eq_zero.mp hzero).resolve_left hp
  intro l
  exact Nat.eq_zero_of_le_zero (hz ▸ single_le_sum (f := fun l => heavy q lines S l*heavy q lines T l)
    (fun _ _ => Nat.zero_le _) (mem_univ l))


theorem packing_arithmetic (q t : ℕ) (hq : 2 ≤ q) (h : t * M q ≤ N q) :
    t ≤ q^2*(q-1) := by
  have he : N q = q^2*(q-1)*M q + A q := by
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
    simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
    unfold N M A
    ring
  have ha : A q < M q := by
    unfold M
    have hp : 0 < A q := by unfold A; positivity
    have hm := Nat.mul_lt_mul_of_pos_right (show 1 < q+1 by omega) hp
    simpa using hm
  by_contra! ht
  have hh := Nat.mul_le_mul_right (M q) (show q^2*(q-1)+1 ≤ t by omega)
  rw [Nat.add_mul, Nat.one_mul] at hh
  omega

theorem family_heavy_le_one {I : Type*} [Fintype I] (q : ℕ) (hq : 2 ≤ q)
    (lines : L → Finset P) (S : I → Finset P)
    (hN : Fintype.card L = N q) (hS : ∀ i, (S i).card = M q)
    (hr : ∀ p : P, (∑ l : L, if p ∈ lines l then 1 else 0 : ℕ) = q^4+1)
    (hu : ∀ p r : P, p ≠ r →
      (∑ l : L, if p ∈ lines l ∧ r ∈ lines l then 1 else 0 : ℕ) = 1)
    (ht : ∀ i l, count lines (S i) l = q+1 ∨ count lines (S i) l = q^2+q+1)
    (hd : ∀ i j, i ≠ j → Disjoint (S i) (S j)) :
    ∀ l : L, (∑ i : I, heavy q lines (S i) l) ≤ 1 := by
  classical
  intro l
  apply sum_le_one_iff.mpr
  intro i j hi hj hni hnj
  have hij : i = j := by
    by_contra hne
    have hz := no_common_heavy q hq lines (S i) (S j) hN (hS i) (hS j)
      hr hu (ht i) (ht j) (hd i j hne) l
    exact (Nat.mul_ne_zero hni hnj) hz
  refine ⟨hij, ?_⟩
  unfold heavy at *
  by_cases hh : count lines (S i) l = q^2+q+1 <;> simp_all

theorem packing_bound {I : Type*} [Fintype I] (q : ℕ) (hq : 2 ≤ q)
    (lines : L → Finset P) (S : I → Finset P)
    (hN : Fintype.card L = N q) (hS : ∀ i, (S i).card = M q)
    (hr : ∀ p : P, (∑ l : L, if p ∈ lines l then 1 else 0 : ℕ) = q^4+1)
    (hu : ∀ p r : P, p ≠ r →
      (∑ l : L, if p ∈ lines l ∧ r ∈ lines l then 1 else 0 : ℕ) = 1)
    (ht : ∀ i l, count lines (S i) l = q+1 ∨ count lines (S i) l = q^2+q+1)
    (hd : ∀ i j, i ≠ j → Disjoint (S i) (S j)) :
    Fintype.card I ≤ q^2*(q-1) := by
  classical
  have hl := family_heavy_le_one q hq lines S hN hS hr hu ht hd
  have hc := sum_le_sum (s := (univ : Finset L)) (fun l _ => hl l)
  rw [sum_comm] at hc
  simp_rw [heavy_sum q hq lines _ hN (hS _) hr (ht _)] at hc
  simp only [sum_const, card_univ, nsmul_eq_mul,hN,mul_one] at hc
  exact packing_arithmetic q _ hq hc


theorem complement_size {I : Type*} [Fintype I] [Fintype P]
    (q : ℕ) (hq : 2 ≤ q) (S : I → Finset P)
    (hP : Fintype.card P = N q) (hI : Fintype.card I = q^2*(q-1))
    (hS : ∀ i, (S i).card = M q)
    (hd : ∀ i j, i ≠ j → Disjoint (S i) (S j)) :
    ((univ.biUnion S)ᶜ : Finset P).card = A q := by
  classical
  rw [card_compl, card_biUnion (fun i _ j _ hij => hd i j hij)]
  simp only [hS,sum_const,card_univ,nsmul_eq_mul,hP,hI]
  have he : N q = q^2*(q-1)*M q + A q := by
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
    simp only [Nat.succ_sub_one,Nat.succ_eq_add_one]
    unfold N M A
    ring
  change N q - (q^2*(q-1)*M q) = A q
  omega

theorem complement_two_intersections {I : Type*} [Fintype I] [Fintype P]
    (q : ℕ) (hq : 2 ≤ q) (lines : L → Finset P) (S : I → Finset P)
    (hN : Fintype.card L = N q) (hI : Fintype.card I = q^2*(q-1))
    (hS : ∀ i, (S i).card = M q) (hline : ∀ l, (lines l).card = q^4+1)
    (hr : ∀ p : P, (∑ l : L, if p ∈ lines l then 1 else 0 : ℕ) = q^4+1)
    (hu : ∀ p r : P, p ≠ r →
      (∑ l : L, if p ∈ lines l ∧ r ∈ lines l then 1 else 0 : ℕ) = 1)
    (ht : ∀ i l, count lines (S i) l = q+1 ∨ count lines (S i) l = q^2+q+1)
    (hd : ∀ i j, i ≠ j → Disjoint (S i) (S j)) :
    ∀ l, count lines (univ.biUnion S)ᶜ l = 1 ∨
      count lines (univ.biUnion S)ᶜ l = q^2+1 := by
  classical
  intro l
  have hsum := family_heavy_le_one q hq lines S hN hS hr hu ht hd l
  have hcount : count lines (univ.biUnion S) l = ∑ i : I, count lines (S i) l := by
    unfold count
    rw [biUnion_inter, card_biUnion]
    intro i _ j _ hij
    exact disjoint_of_subset_left (inter_subset_left) (disjoint_of_subset_right inter_subset_left (hd i j hij))
  have he : count lines (univ.biUnion S) l =
      q^2*(q-1)*(q+1)+q^2*(∑ i : I, heavy q lines (S i) l) := by
    rw [hcount]
    simp_rw [count_decomposition q lines (S _) l (ht _ l)]
    rw [sum_add_distrib, ← mul_sum, sum_const,card_univ,nsmul_eq_mul,hI]
    rfl
  have hf : q^2*(q-1)*(q+1)+q^2 = q^4 := by
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
    simp only [Nat.succ_sub_one,Nat.succ_eq_add_one]
    ring
  have hc : count lines (univ.biUnion S)ᶜ l =
      q^4+1-count lines (univ.biUnion S) l := by
    unfold count
    have hEq : ((univ.biUnion S)ᶜ ∩ lines l) = lines l \ univ.biUnion S := by
      ext p
      simp [and_comm]
    rw [hEq,card_sdiff,hline]
  rw [hc,he]
  rcases Nat.eq_zero_or_pos (∑ i : I, heavy q lines (S i) l) with hz|hp
  · right
    rw [hz,Nat.mul_zero,Nat.add_zero]
    omega
  · left
    have h1 : (∑ i : I, heavy q lines (S i) l) = 1 := by omega
    rw [h1,Nat.mul_one,hf]
    omega

end FiniteGeometry.ScatteredPacking
