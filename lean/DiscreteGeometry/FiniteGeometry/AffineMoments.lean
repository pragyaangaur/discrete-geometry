import Mathlib.FieldTheory.ChevalleyWarning
import Mathlib.Tactic

namespace FiniteGeometry.AffineMoments
open Finset MvPolynomial
open scoped BigOperators

variable {K ι σ : Type*} [Field K] [Fintype K] [DecidableEq K]
  [Fintype σ] [DecidableEq σ]

/-- Total-degree weight of a monomial in finitely many coordinate variables. -/
def weight (d : σ →₀ ℕ) : ℕ := ∑ i, d i

/-- Product of coordinate powers, evaluated on the point. -/
def monomialValue (d : σ →₀ ℕ) (x : σ → K) : K := ∏ i, x i ^ d i

theorem weight_eq_finsupp (d : σ →₀ ℕ) :
    weight d = d.sum (fun _ e => e) := by
  classical
  rw [weight, Finsupp.sum_fintype]
  simp

theorem line_monomial_sum_zero (d : σ →₀ ℕ)
    (p v : σ → K) (hd : weight d < Fintype.card K - 1) :
    ∑ t : K, monomialValue d (fun i => p i + t * v i) = 0 := by
  classical
  let g : σ → MvPolynomial (Fin 1) K :=
    fun i => C (p i) + C (v i) * X (0 : Fin 1)
  let f : MvPolynomial (Fin 1) K := ∏ i, g i ^ d i
  have hg : ∀ i, (g i).totalDegree ≤ 1 := by
    intro i
    dsimp [g]
    apply (totalDegree_add _ _).trans
    rw [totalDegree_C, max_eq_right (Nat.zero_le _)]
    exact (totalDegree_mul _ _).trans (by simp)
  have hf : f.totalDegree ≤ weight d := by
    dsimp [f,weight]
    apply (totalDegree_finsetProd _ _).trans
    apply sum_le_sum
    intro i hi
    exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (d i) (hg i))
  have hsum := MvPolynomial.sum_eval_eq_zero f (by simpa using hf.trans_lt hd)
  have he : (∑ x : Fin 1 → K, MvPolynomial.eval x f) =
      ∑ t : K, monomialValue d (fun i => p i + t * v i) := by
    let e : (Fin 1 → K) ≃ K := Equiv.funUnique (Fin 1) K
    rw [← e.sum_comp]
    apply sum_congr rfl
    intro x hx
    simp [f,g,monomialValue,e,Equiv.funUnique,mul_comm]
  rw [he] at hsum
  exact hsum

theorem ambient_monomial_sum_zero [Nonempty σ] (d : σ →₀ ℕ)
    (hd : weight d < Fintype.card K - 1) :
    ∑ x : σ → K, monomialValue d x = 0 := by
  classical
  have hm : (MvPolynomial.monomial d (1 : K)).totalDegree = weight d := by
    rw [totalDegree_monomial _ one_ne_zero,weight_eq_finsupp]
  have hq : 1 ≤ Fintype.card σ := Fintype.card_pos
  have hbound : (MvPolynomial.monomial d (1 : K)).totalDegree <
      (Fintype.card K - 1) * Fintype.card σ := by
    rw [hm]
    exact hd.trans_le (by simpa using Nat.mul_le_mul_left (Fintype.card K - 1) hq)
  simpa [monomialValue, MvPolynomial.eval_monomial, Finsupp.prod_fintype] using
    (MvPolynomial.sum_eval_eq_zero (MvPolynomial.monomial d (1 : K)) hbound)

/-- The parameterization of a partition into singleton points and affine lines.
Its bijectivity means each point occurs exactly once, with each line parameter
running over the entire field. -/
def partitionMap {S : Finset (σ → K)} (p v : ι → σ → K) :
    {x // x ∈ S} ⊕ (ι × K) → σ → K
  | Sum.inl x => x.val
  | Sum.inr (j,t) => fun i => p j i + t * v j i

theorem singleton_monomial_moment_zero [Nonempty σ] [Fintype ι]
    (S : Finset (σ → K)) (p v : ι → σ → K)
    (hp : Function.Bijective (partitionMap (S:=S) p v))
    (d : σ →₀ ℕ) (hd : weight d < Fintype.card K - 1) :
    ∑ x ∈ S, monomialValue d x = 0 := by
  classical
  let e : {x // x ∈ S} ⊕ (ι × K) ≃ (σ → K) := Equiv.ofBijective _ hp
  have hsum := e.sum_comp (monomialValue d)
  rw [Fintype.sum_sum_type] at hsum
  change (∑ x : {x // x ∈ S}, monomialValue d x.val) +
      (∑ jt : ι × K, monomialValue d (fun i => p jt.1 i + jt.2 * v jt.1 i)) =
      ∑ x : σ → K, monomialValue d x at hsum
  rw [Fintype.sum_prod_type, ambient_monomial_sum_zero d hd] at hsum
  simp only [line_monomial_sum_zero d _ _ hd, sum_const_zero, add_zero] at hsum
  simpa [Finset.sum_attach] using hsum

theorem singleton_polynomial_moment_zero [Nonempty σ] [Fintype ι]
    (S : Finset (σ → K)) (p v : ι → σ → K)
    (hp : Function.Bijective (partitionMap (S:=S) p v))
    (f : MvPolynomial σ K) (hf : f.totalDegree < Fintype.card K - 1) :
    ∑ x ∈ S, MvPolynomial.eval x f = 0 := by
  classical
  simp only [MvPolynomial.eval_eq']
  rw [sum_comm]
  apply sum_eq_zero
  intro d hd
  rw [← mul_sum]
  have hdeg : weight d ≤ f.totalDegree := by
    rw [weight_eq_finsupp]
    exact le_totalDegree hd
  change f.coeff d * (∑ x ∈ S, monomialValue d x) = 0
  rw [singleton_monomial_moment_zero S p v hp d (hdeg.trans_lt hf),mul_zero]

/-- The singleton cardinality is divisible by the field size, since every
line contains exactly that many points and the ambient dimension is positive. -/
theorem singleton_card_dvd [Nonempty σ] [Fintype ι]
    (S : Finset (σ → K)) (p v : ι → σ → K)
    (hp : Function.Bijective (partitionMap (S:=S) p v)) :
    Fintype.card K ∣ S.card := by
  classical
  let e : {x // x ∈ S} ⊕ (ι × K) ≃ (σ → K) := Equiv.ofBijective _ hp
  have hcard := Fintype.card_congr e
  simp only [Fintype.card_sum, Fintype.card_coe, Fintype.card_prod,
    Fintype.card_fun] at hcard
  have hpos : 0 < Fintype.card σ := Fintype.card_pos
  have hd : Fintype.card K ∣ Fintype.card K ^ Fintype.card σ := dvd_pow_self _ (by omega)
  rw [← hcard] at hd
  exact (Nat.dvd_add_iff_left (dvd_mul_left (Fintype.card K) (Fintype.card ι))).mpr hd

theorem nonempty_singletons_card_ge_field [Nonempty σ] [Fintype ι]
    (S : Finset (σ → K)) (p v : ι → σ → K)
    (hp : Function.Bijective (partitionMap (S:=S) p v)) (hS : S.Nonempty) :
    Fintype.card K ≤ S.card :=
  Nat.le_of_dvd (Finset.card_pos.mpr hS) (singleton_card_dvd S p v hp)

/-- Affine-point separation by a linear polynomial of one coordinate. -/
theorem separates_point {x y : σ → K} (hxy : x ≠ y) :
    ∃ f : MvPolynomial σ K, f.totalDegree ≤ 1 ∧
      eval y f = 0 ∧ eval x f ≠ 0 := by
  classical
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hxy
  let f : MvPolynomial σ K := X i - C (y i)
  refine ⟨f, ?_, ?_, ?_⟩
  · exact (totalDegree_sub _ _).trans (by simp [f])
  · simp [f]
  · simpa [f, sub_ne_zero] using hi

/-- Separate an off-line point from two distinct points on the line. -/
theorem separates_line {a b x : σ → K} (hab : a ≠ b)
    (hx : ¬ ∃ t : K, x = fun i => a i + t * (b i - a i)) :
    ∃ f : MvPolynomial σ K, f.totalDegree ≤ 1 ∧
      eval a f = 0 ∧ eval b f = 0 ∧ eval x f ≠ 0 := by
  classical
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hab
  have hbi : b i - a i ≠ 0 := sub_ne_zero.mpr (Ne.symm hi)
  let t : K := (x i - a i) / (b i - a i)
  have hjex : ∃ j, x j ≠ a j + t * (b j - a j) :=
    Function.ne_iff.mp fun he => hx ⟨t,he⟩
  obtain ⟨j,hj⟩ := hjex
  let f : MvPolynomial σ K :=
    C (b i - a i) * (X j - C (a j)) - C (b j - a j) * (X i - C (a i))
  have hdeg (k : σ) : (X k - C (a k)).totalDegree ≤ 1 :=
    (totalDegree_sub _ _).trans (by simp)
  have hdeg' (c : K) (k : σ) : (C c * (X k - C (a k))).totalDegree ≤ 1 :=
    (totalDegree_mul _ _).trans (by simpa using hdeg k)
  refine ⟨f, (totalDegree_sub _ _).trans (max_le (hdeg' _ _) (hdeg' _ _)), ?_, ?_, ?_⟩
  · simp [f]
  · simp [f,mul_comm]
  · intro he
    have he' : (b i - a i) * (x j - a j) = (b j - a j) * (x i - a i) := by
      simpa [f,sub_eq_zero] using he
    apply hj
    dsimp [t]
    field_simp [hbi]
    linear_combination he'

/-- A low-degree polynomial that vanishes at all but one singleton is impossible. -/
theorem no_separator [Nonempty σ] [Fintype ι]
    (S : Finset (σ → K)) (p v : ι → σ → K)
    (hp : Function.Bijective (partitionMap (S:=S) p v))
    (x : σ → K) (hx : x ∈ S) (f : MvPolynomial σ K)
    (hdeg : f.totalDegree < Fintype.card K - 1)
    (hzero : ∀ y ∈ S, y ≠ x → eval y f = 0) :
    eval x f = 0 := by
  classical
  have hsum := singleton_polynomial_moment_zero S p v hp f hdeg
  rw [sum_eq_single x (fun y hy hne => hzero y hy hne) (fun hn => (hn hx).elim)] at hsum
  exact hsum

/-- If the singleton set has exactly q elements, every triple is collinear.
We prove this using a polynomial of degree at most q-2 separating one of
three noncollinear points from every other singleton. -/
theorem field_size_singletons_collinear [Nonempty σ] [Fintype ι]
    (S : Finset (σ → K)) (p v : ι → σ → K)
    (hp : Function.Bijective (partitionMap (S:=S) p v))
    (hcard : S.card = Fintype.card K)
    (a b x : σ → K) (ha : a ∈ S) (hb : b ∈ S) (hx : x ∈ S) (hab : a ≠ b) :
    ∃ t : K, x = fun i => a i + t * (b i - a i) := by
  classical
  by_contra hnc
  have hxa : x ≠ a := by
    intro he
    apply hnc
    exact ⟨0,by simp [he]⟩
  have hxb : x ≠ b := by
    intro he
    apply hnc
    exact ⟨1,by funext i; simp [he]⟩
  obtain ⟨g,hg,hga,hgb,hgx⟩ := separates_line hab hnc
  let T := ((S.erase x).erase a).erase b
  have hT : ∀ y ∈ T, y ≠ x := by
    intro y hy
    simpa [T] using (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).2).1
  have hex : ∀ y : T, ∃ f : MvPolynomial σ K,
      f.totalDegree ≤ 1 ∧ eval y.val f = 0 ∧ eval x f ≠ 0 :=
    fun y => separates_point (Ne.symm (hT y.val y.property))
  choose fs hfdeg hfzero hfnz using hex
  let f : MvPolynomial σ K := g * ∏ y : T, fs y
  have hfdeg' : f.totalDegree ≤ 1 + T.card := by
    unfold f
    apply (totalDegree_mul _ _).trans
    apply Nat.add_le_add hg
    apply (totalDegree_finsetProd _ _).trans
    simpa using (Finset.sum_le_sum (s:=Finset.univ) fun y _ => hfdeg y)
  have htcard : T.card + 3 = S.card := by
    dsimp [T]
    rw [card_erase_of_mem (by simp [hb,Ne.symm hab,Ne.symm hxb]),
      card_erase_of_mem (by simp [ha,Ne.symm hxa]),card_erase_of_mem hx]
    have h3 : 3 ≤ S.card := by
      have hs : ({x,a,b} : Finset (σ → K)) ⊆ S := by
        intro z hz
        simp only [mem_insert,mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact hx
        · exact ha
        · exact hb
      have h := Finset.card_le_card hs
      simpa [hxa,hxb,hab] using h
    omega
  have hfsmall : f.totalDegree < Fintype.card K - 1 := by omega
  have hz : ∀ y ∈ S, y ≠ x → eval y f = 0 := by
    intro y hy hyn
    by_cases hya : y = a
    · subst y
      simp [f,hga]
    by_cases hyb : y = b
    · subst y
      simp [f,hgb]
    have hyt : y ∈ T := by simp [T,hy,hyn,hya,hyb]
    have hzprod : (∏ z : T, eval y (fs z)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ (⟨y,hyt⟩ : T)) (hfzero ⟨y,hyt⟩)
    simp only [f,map_mul,map_prod,hzprod,mul_zero]
  have hfx : eval x f ≠ 0 := by
    have hnp : (∏ z : T, eval x (fs z)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun z _ => hfnz z)
    simpa [f,mul_ne_zero_iff] using And.intro hgx hnp
  exact hfx (no_separator S p v hp x hx f hfsmall hz)

/-- The affine line generated by two distinct points has exactly q points. -/
theorem affine_line_card (a b : σ → K) (hab : a ≠ b) :
    (Finset.univ.image (fun t : K => fun i => a i + t * (b i - a i))).card =
      Fintype.card K := by
  classical
  rw [Finset.card_image_of_injective]
  · simp
  · intro t u he
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hab
    have hh := congrFun he i
    have hmul : t * (b i - a i) = u * (b i - a i) := add_left_cancel hh
    exact (mul_right_cancel₀ (sub_ne_zero.mpr (Ne.symm hi))) hmul

/-- A singleton set of field-size is exactly an affine line. -/
theorem field_size_singletons_is_line [Nonempty σ] [Fintype ι]
    (S : Finset (σ → K)) (p v : ι → σ → K)
    (hp : Function.Bijective (partitionMap (S:=S) p v))
    (hcard : S.card = Fintype.card K) :
    ∃ a b : σ → K, a ≠ b ∧
      S = Finset.univ.image (fun t : K => fun i => a i + t * (b i - a i)) := by
  classical
  have hq : 1 < Fintype.card K := Fintype.one_lt_card
  obtain ⟨a,b,ha,hb,hab⟩ := Finset.one_lt_card_iff.mp (by omega : 1 < S.card)
  let L : Finset (σ → K) := Finset.univ.image (fun t : K => fun i => a i + t * (b i - a i))
  have hsub : S ⊆ L := by
    intro x hx
    obtain ⟨t,ht⟩ := field_size_singletons_collinear S p v hp hcard a b x ha hb hx hab
    exact Finset.mem_image.mpr ⟨t,Finset.mem_univ _,ht.symm⟩
  have hL := affine_line_card a b hab
  exact ⟨a,b,hab,Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; exact hL.le)⟩

/-- A nonempty singleton set containing no entire affine line has at least 2q
points.  The no-line hypothesis is necessary for irreducibility. -/
theorem no_line_singletons_card_ge_twice_field [Nonempty σ] [Fintype ι]
    (S : Finset (σ → K)) (p v : ι → σ → K)
    (hp : Function.Bijective (partitionMap (S:=S) p v)) (hS : S.Nonempty)
    (hno : ∀ a b : σ → K, a ≠ b →
      ¬ Finset.univ.image (fun t : K => fun i => a i + t * (b i - a i)) ⊆ S) :
    2 * Fintype.card K ≤ S.card := by
  classical
  have hd := singleton_card_dvd S p v hp
  obtain ⟨k,hk⟩ := hd
  have hpos : 0 < S.card := Finset.card_pos.mpr hS
  have hne : S.card ≠ Fintype.card K := by
    intro he
    obtain ⟨a,b,hab,hL⟩ := field_size_singletons_is_line S p v hp he
    exact hno a b hab (by rw [← hL])
  have hk2 : 2 ≤ k := by
    by_contra! h
    interval_cases k <;> simp_all
  rw [hk, mul_comm 2]
  exact Nat.mul_le_mul_left _ hk2

section Ternary

abbrev TPoint := Fin 3 → ZMod 3

def ternaryBases : Fin 7 → TPoint := ![
  ![0,0,0], ![0,0,1], ![0,0,2], ![0,1,0], ![0,1,1], ![1,0,2], ![2,0,2]]

def ternaryDirections : Fin 7 → TPoint := ![
  ![1,1,1], ![1,2,0], ![0,1,0], ![1,2,0], ![1,0,2], ![0,1,0], ![0,1,1]]

def ternarySingletons : Finset TPoint :=
  {![0,2,0], ![0,2,1], ![1,0,1], ![1,2,0], ![2,0,0], ![2,0,1]}

def noLine (S : Finset TPoint) : Prop :=
  ∀ a b : TPoint, a ≠ b →
    ¬ Finset.univ.image (fun t : ZMod 3 => fun i => a i + t * (b i - a i)) ⊆ S

def crossesPlanes (p v : Fin 7 → TPoint) : Prop :=
  ∀ a : TPoint, a ≠ 0 → ∀ c : ZMod 3,
    ∃ j : Fin 7, ∃! t : ZMod 3, ∑ i, a i * (p j i + t * v j i) = c

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ternary_partition_bijective :
    Function.Bijective (partitionMap (S:=ternarySingletons) ternaryBases ternaryDirections) := by
  constructor
  · decide
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ternary_no_line : noLine ternarySingletons := by
  unfold noLine
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ternary_crosses_planes : crossesPlanes ternaryBases ternaryDirections := by
  unfold crossesPlanes ExistsUnique
  decide

theorem ternary_singleton_card : ternarySingletons.card = 6 := by decide

/-- The minimum positive singleton count for line partitions of AG(3,3)
with no singleton line and with all affine planes crossed is six. -/
theorem ternary_six_optimal :
    (∃ (S : Finset TPoint) (p v : Fin 7 → TPoint),
      Function.Bijective (partitionMap (S:=S) p v) ∧ noLine S ∧ crossesPlanes p v ∧ S.card = 6) ∧
    (∀ (J : Type) [Fintype J] (S : Finset TPoint) (p v : J → TPoint),
      Function.Bijective (partitionMap (S:=S) p v) → S.Nonempty → noLine S → 6 ≤ S.card) := by
  refine ⟨⟨ternarySingletons,ternaryBases,ternaryDirections,ternary_partition_bijective,
      ternary_no_line,ternary_crosses_planes,ternary_singleton_card⟩, ?_⟩
  intro J inst S p v hpart hS hno
  exact no_line_singletons_card_ge_twice_field S p v hpart hS hno

end Ternary

end FiniteGeometry.AffineMoments
