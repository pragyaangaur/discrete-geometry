import FiniteGeometry.AffineMoments
import Mathlib.Algebra.Ring.GeomSum

namespace FiniteGeometry.PrimeSingletons
open Finset MvPolynomial
open scoped BigOperators

variable {K σ ι : Type*} [Field K] [Fintype K] [DecidableEq K]
  [Fintype σ] [DecidableEq σ]

/-- Removing two evaluations of a power of affine polynomials with the same
linear part lowers the total degree by one. -/
theorem power_difference_degree (A B : MvPolynomial σ K)
    (hA : A.totalDegree ≤ 1) (hB : B.totalDegree ≤ 1)
    (hd : (A-B).totalDegree = 0) (n : ℕ) :
    (A^(n+1)-B^(n+1)).totalDegree ≤ n := by
  induction n with
  | zero => simp [hd]
  | succ n ih =>
    rw [show A^(n.succ+1)-B^(n.succ+1) =
      A^(n+1)*(A-B)+(A^(n+1)-B^(n+1))*B by simp only [Nat.succ_eq_add_one,pow_succ]; ring]
    apply (totalDegree_add _ _).trans
    apply max_le
    · apply (totalDegree_mul _ _).trans
      have h := totalDegree_pow A (n+1)
      rw [hd]
      have hm : (n+1)*A.totalDegree ≤ n+1 := by simpa using Nat.mul_le_mul_left (n+1) hA
      omega
    · apply (totalDegree_mul _ _).trans
      omega

noncomputable def linearPoly (u : σ → K) : MvPolynomial σ K :=
  ∑ i, C (u i) * X i

def dot (u x : σ → K) : K := ∑ i, u i * x i

theorem linearPoly_degree (u : σ → K) : (linearPoly u).totalDegree ≤ 1 := by
  apply totalDegree_finsetSum_le
  intro i hi
  exact (totalDegree_mul _ _).trans (by simp)

theorem linearPoly_eval (u x : σ → K) : eval x (linearPoly u) = dot u x := by
  simp [linearPoly,dot]

def fiberCount (S : Finset (σ → K)) (u : σ → K) (a : K) : ℕ :=
  (S.filter fun x => dot u x = a).card

theorem sum_indicator (S : Finset (σ → K)) (u : σ → K) (a : K) :
    (∑ x ∈ S, if dot u x = a then (1 : K) else 0) = (fiberCount S u a : K) := by
  classical
  rw [← Finset.sum_filter]
  simp [fiberCount]

/-- All affine-plane fibers of the singleton set have equal counts in the
field. This follows from the degree cancellation of two shifted powers. -/
theorem fiber_cast_eq [Nonempty σ] [Fintype ι]
    (S : Finset (σ → K)) (p v : ι → σ → K)
    (hp : Function.Bijective (AffineMoments.partitionMap (S:=S) p v))
    (u : σ → K) (a b : K) :
    (fiberCount S u a : K) = (fiberCount S u b : K) := by
  classical
  let A := linearPoly u - C a
  let B := linearPoly u - C b
  let q := Fintype.card K
  let f := A^(q-1)-B^(q-1)
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hA : A.totalDegree ≤ 1 := by
    exact (totalDegree_sub _ _).trans (by simpa using linearPoly_degree u)
  have hB : B.totalDegree ≤ 1 := by
    exact (totalDegree_sub _ _).trans (by simpa using linearPoly_degree u)
  have hd : (A-B).totalDegree = 0 := by
    rw [show A-B = C (b-a) by dsimp [A,B]; rw [map_sub]; ring, totalDegree_C]
  have hf : f.totalDegree < q-1 := by
    have hh := power_difference_degree A B hA hB hd (q-2)
    rw [show q-2+1 = q-1 by omega] at hh
    exact hh.trans_lt (by omega)
  have hsum := AffineMoments.singleton_polynomial_moment_zero S p v hp f hf
  have he (x : σ → K) : eval x f =
      (if dot u x = b then (1 : K) else 0) - (if dot u x = a then 1 else 0) := by
    have hpow (c : K) : (dot u x - c)^(q-1) = if dot u x = c then 0 else 1 := by
      by_cases h : dot u x = c
      · simp [h, zero_pow (by omega : q-1 ≠ 0)]
      · simp [q,h, FiniteField.pow_card_sub_one_eq_one (dot u x-c) (sub_ne_zero.mpr h)]
    simp only [f,A,B,map_sub,map_pow,map_C,linearPoly_eval,hpow]
    split <;> split <;> simp_all
  simp_rw [he] at hsum
  rw [sum_sub_distrib,sum_indicator,sum_indicator,sub_eq_zero] at hsum
  exact hsum.symm

theorem prime_fiber_mod_eq {q : ℕ} [Fact q.Prime] [Fintype ι] [Nonempty σ]
    (S : Finset (σ → ZMod q)) (p v : ι → σ → ZMod q)
    (hp : Function.Bijective (AffineMoments.partitionMap (S:=S) p v))
    (u : σ → ZMod q) (a b : ZMod q) :
    fiberCount S u a % q = fiberCount S u b % q :=
  (ZMod.natCast_eq_natCast_iff' _ _ _).mp (fiber_cast_eq S p v hp u a b)


/-- Unique normalized normal vectors for parallel classes of affine planes. -/
abbrev Normal (K : Type*) := (K × K) ⊕ (K ⊕ Unit)

def normal : Normal K → Fin 3 → K
  | Sum.inl (a,b) => ![1,a,b]
  | Sum.inr (Sum.inl a) => ![0,1,a]
  | Sum.inr (Sum.inr _) => ![0,0,1]

theorem normal_card : Fintype.card (Normal K) = Fintype.card K ^ 2 + Fintype.card K + 1 := by
  simp [pow_two,add_assoc]

theorem normal_ne_zero (a : Normal K) : normal a ≠ 0 := by
  rcases a with a | a
  · intro h
    have h' := congrFun h 0
    simpa [normal] using h'
  · rcases a with a | a
    · intro h
      have h' := congrFun h 1
      simpa [normal] using h'
    · intro h
      have h' := congrFun h 2
      simpa [normal] using h'

theorem sum_linear_zero (c z : K) (hz : z ≠ 0) :
    (∑ x : K, if c + x*z = 0 then (1:ℕ) else 0) = 1 := by
  classical
  rw [Finset.sum_eq_single ((-c)/z)]
  · have he : c + (-c/z)*z = 0 := by field_simp; ring
    simp [he]
  · intro b _ hb
    have hne : c + b*z ≠ 0 := by
      intro he
      apply hb
      apply (eq_div_iff hz).mpr
      linear_combination he
    simp [hne]
  · simp

theorem card_linear_zero (c z : K) (hz : z ≠ 0) :
    (Finset.univ.filter fun x : K => c+x*z=0).card = 1 := by
  simpa using sum_linear_zero c z hz

/-- Every distinct point pair occurs in exactly q+1 parallel plane classes. -/
theorem normal_orthogonal_count (d : Fin 3 → K) (hd : d ≠ 0) :
    (∑ a : Normal K, if dot (normal a) d = 0 then (1:ℕ) else 0) =
      Fintype.card K + 1 := by
  classical
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_sum_type]
  simp [dot,normal,Fin.sum_univ_three]
  by_cases h2 : d 2 = 0
  · by_cases h1 : d 1 = 0
    · have h0 : d 0 ≠ 0 := by
        intro h
        apply hd
        funext i
        fin_cases i <;> assumption
      simp [h0,h1,h2]
    · have hw : (∑ a : K, if d 0 + a*d 1=0 then 1 else 0) = 1 := sum_linear_zero _ _ h1
      simp [h2,h1,Finset.filter_const]
      have hc (x : K) : (if d 0+x*d 1=0 then (univ : Finset K) else ∅).card =
          Fintype.card K * (if d 0+x*d 1=0 then 1 else 0) := by
        split <;> simp
      simp_rw [hc]
      rw [← Finset.mul_sum,hw,mul_one]
  · simp [card_linear_zero _ _ h2,h2]


/-- Number of ordered distinct point pairs in the same affine plane fiber. -/
def orderedPairs (S : Finset (Fin 3 → K)) (u : Fin 3 → K) : ℕ :=
  ∑ x ∈ S, ∑ y ∈ S, if x ≠ y ∧ dot u x = dot u y then 1 else 0

theorem dot_sub (u x y : Fin 3 → K) :
    dot u (x-y) = dot u x - dot u y := by
  simp [dot,mul_sub,Finset.sum_sub_distrib]

theorem sum_normal_pair (x y : Fin 3 → K) :
    (∑ a : Normal K, if x ≠ y ∧ dot (normal a) x = dot (normal a) y then (1:ℕ) else 0) =
      if x=y then 0 else (Fintype.card K+1) := by
  classical
  by_cases h : x=y
  · simp [h]
  · simp only [h,ne_eq,not_false_eq_true,true_and,ite_false]
    have hd : x-y ≠ 0 := sub_ne_zero.mpr h
    simpa only [dot_sub,sub_eq_zero] using normal_orthogonal_count (x-y) hd

theorem sum_ordered_pairs (S : Finset (Fin 3 → K)) :
    (∑ a : Normal K, orderedPairs S (normal a)) =
      S.card * (S.card-1) * (Fintype.card K+1) := by
  classical
  unfold orderedPairs
  rw [Finset.sum_comm]
  have h (x : Fin 3 → K) (hx : x ∈ S) :
      (∑ a : Normal K, ∑ y ∈ S, if x ≠ y ∧ dot (normal a) x = dot (normal a) y then (1:ℕ) else 0) =
      (S.card-1) * (Fintype.card K+1) := by
    rw [Finset.sum_comm]
    simp_rw [sum_normal_pair]
    rw [← Finset.sum_erase_add _ _ hx]
    simp [Finset.sum_ite,hx]
    rw [Finset.filter_eq_self.mpr (fun y hy => Ne.symm (Finset.mem_erase.mp hy).1),
      Finset.card_erase_of_mem hx]
  rw [Finset.sum_congr rfl h]
  simp [mul_assoc]


theorem fiber_sum (S : Finset (σ → K)) (u : σ → K) :
    ∑ a : K, fiberCount S u a = S.card := by
  classical
  simpa [fiberCount] using
    (Finset.sum_card_fiberwise_eq_card_filter S (Finset.univ : Finset K) (dot u))

theorem ordered_pairs_fiber_formula (S : Finset (Fin 3 → K)) (u : Fin 3 → K) :
    orderedPairs S u = ∑ a : K, fiberCount S u a * (fiberCount S u a - 1) := by
  classical
  unfold orderedPairs
  have h (x : Fin 3 → K) (hx : x ∈ S) :
      (∑ y ∈ S, if x ≠ y ∧ dot u x = dot u y then 1 else 0) =
      fiberCount S u (dot u x) - 1 := by
    have hm : x ∈ S.filter (fun y => dot u y = dot u x) := by simp [hx]
    have he : S.filter (fun y => x ≠ y ∧ dot u x = dot u y) =
        (S.filter (fun y => dot u y = dot u x)).erase x := by
      ext y; simp [and_comm,and_left_comm,and_assoc,eq_comm]
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,he,Finset.card_erase_of_mem hm]
    rfl
  rw [Finset.sum_congr rfl h,← Finset.sum_fiberwise' S (dot u) (fun a => fiberCount S u a - 1)]
  simp [fiberCount]


/-- A size-2q count vector with common positive residue modulo q has only
the two possible forms: all entries two, or one q+1 and the rest one. -/
theorem positive_residue_pair_formula {α : Type*} [Fintype α]
    (c : α → ℕ) (q r : ℕ) (hq : 0 < q) (hcard : Fintype.card α = q)
    (hsum : ∑ a, c a = 2*q) (hmod : ∀ a, c a % q = r) (hr : 0 < r) :
    ∃ k : ℕ, ∑ a, c a * (c a-1) = 2*q + q*(q-1)*k := by
  classical
  let d : α → ℕ := fun a => c a / q
  have hrepr (a : α) : c a = q*d a+r := by
    have h := Nat.mod_add_div (c a) q
    rw [hmod a] at h
    simpa [d,Nat.add_comm] using h.symm
  have hsum' : q * ((∑ a, d a)+r) = q*2 := by
    calc
      _ = ∑ a, c a := by
        simp_rw [hrepr,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,hcard]
        simp [Nat.mul_add]
      _ = _ := by rw [hsum,Nat.mul_comm]
  have hd : (∑ a, d a)+r=2 := Nat.eq_of_mul_eq_mul_left hq hsum'
  have hcases : r=1 ∨ r=2 := by omega
  rcases hcases with rfl | rfl
  · have hd1 : ∑ a, d a = 1 := by omega
    have hle (a : α) : d a ≤ 1 := by
      have hh := Finset.single_le_sum (s:=Finset.univ) (f:=d) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
      omega
    have hpoly (a : α) : c a*(c a-1) = q*(q+1)*d a := by
      have hc := hrepr a
      have hh := hle a
      have hd01 : d a=0 ∨ d a=1 := by omega
      rcases hd01 with h0 | h1
      · simp [hc,h0]
      · rw [hc,h1]
        simp [Nat.mul_comm]
    refine ⟨1,?_⟩
    simp_rw [hpoly,← Finset.mul_sum,hd1,mul_one]
    have hq' : q-1+1=q := by omega
    nlinarith
  · have hd0 : ∑ a, d a = 0 := by omega
    have hzero (a : α) : d a=0 := by
      have hh := Finset.single_le_sum (s:=Finset.univ) (f:=d) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
      omega
    have hc (a : α) : c a=2 := by rw [hrepr,hzero]; simp
    refine ⟨0,?_⟩
    simp [hc,hcard,Nat.mul_comm]


/-- The global pair count forbids every parallel class from having the same
residue of its ordered-pair count as a class with two points per plane. -/
theorem not_all_pair_formulas {q : ℕ} [Fact q.Prime]
    (hq : 5 ≤ q) (S : Finset (Fin 3 → ZMod q)) (hcard : S.card = 2*q) :
    ¬ ∀ a : Normal (ZMod q), ∃ k : ℕ,
      orderedPairs S (normal a) = 2*q+q*(q-1)*k := by
  classical
  intro he
  choose k hk using he
  have hsum := sum_ordered_pairs S
  rw [hcard,ZMod.card] at hsum
  simp_rw [hk,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,
    normal_card,ZMod.card,← Finset.mul_sum] at hsum
  have heq : q*(2*(q^2+q+1)+(q-1)*(∑ a, k a)) = q*(2*(2*q-1)*(q+1)) := by
    nlinarith [hsum]
  have hcancel := Nat.eq_of_mul_eq_mul_left (by omega : 0 < q) heq
  let t := q-1
  have hqt : q=t+1 := by dsimp [t]; omega
  have hrel : t*(∑ a, k a)+2=t*(2*(t+2)) := by
    generalize hB : (∑ a, k a) = B at hcancel ⊢
    rw [hqt] at hcancel
    have hh : 2*(t+1)-1=2*t+1 := by omega
    rw [hh,Nat.add_sub_cancel] at hcancel
    nlinarith
  have hdiv : t ∣ 2 := by
    have hd1 : t ∣ t*(∑ a, k a) := dvd_mul_right _ _
    have hd2 : t ∣ t*(∑ a, k a)+2 := by rw [hrel]; exact dvd_mul_right _ _
    exact (Nat.dvd_add_iff_right hd1).mpr hd2
  have ht := Nat.le_of_dvd (by decide : 0 < 2) hdiv
  dsimp [t] at ht
  omega


/-- In a vector of nonnegative multiples of q of sum 2q, either one
entry is 2q or exactly two entries are q. -/
theorem two_fibers_or_one {α : Type*} [Fintype α] [DecidableEq α]
    (c : α → ℕ) (q : ℕ) (hq : 0 < q)
    (hsum : ∑ a, c a = 2*q) (hd : ∀ a, q ∣ c a) :
    (∃ a, c a = 2*q ∧ ∀ b, b ≠ a → c b = 0) ∨
    (∃ a b, a ≠ b ∧ c a = q ∧ c b = q ∧ ∀ x, x ≠ a → x ≠ b → c x = 0) := by
  classical
  have hpos : ∃ a, c a ≠ 0 := by
    by_contra! hn
    simp [hn] at hsum
    omega
  obtain ⟨a,ha⟩ := hpos
  obtain ⟨m,hm⟩ := hd a
  have hma : m ≠ 0 := by intro hh; simp [hm,hh] at ha
  have hca : c a ≤ 2*q := by
    rw [← hsum]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
  have hm2 : m ≤ 2 := Nat.le_of_mul_le_mul_left (by rw [← hm]; simpa [Nat.mul_comm] using hca) hq
  have hcases : m=1 ∨ m=2 := by omega
  have hrem : (∑ x ∈ (Finset.univ.erase a), c x)+c a=2*q := by
    rw [Finset.sum_erase_add _ _ (Finset.mem_univ a),hsum]
  rcases hcases with rfl | rfl
  · have hca' : c a = q := by simpa using hm
    have hrem' : (∑ x ∈ (Finset.univ.erase a), c x)=q := by omega
    obtain ⟨b,hb,hb0⟩ : ∃ b ∈ (Finset.univ.erase a), c b ≠ 0 := by
      by_contra! hn
      have hh := Finset.sum_eq_zero hn
      omega
    have hba : b ≠ a := (Finset.mem_erase.mp hb).1
    have hcb : c b ≤ q := by
      rw [← hrem']
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hb
    have hcb' : c b=q := by
      have hge := Nat.le_of_dvd (Nat.pos_of_ne_zero hb0) (hd b)
      omega
    right
    refine ⟨a,b,Ne.symm hba,hca',hcb',?_⟩
    intro x hxa hxb
    have hx : x ∈ (Finset.univ.erase a).erase b := by simp [hxa,hxb]
    have hh : (∑ y ∈ (Finset.univ.erase a).erase b, c y)+c b=q := by
      rw [Finset.sum_erase_add _ _ hb,hrem']
    have hcx := Finset.single_le_sum (s:=(Finset.univ.erase a).erase b)
      (f:=c) (fun _ _ => Nat.zero_le _) hx
    omega
  · have hca' : c a=2*q := by simpa [Nat.mul_comm] using hm
    left
    refine ⟨a,hca',?_⟩
    intro b hb
    have hbm : b ∈ Finset.univ.erase a := by simp [hb]
    have hcb := Finset.single_le_sum (s:=Finset.univ.erase a) (f:=c)
      (fun _ _ => Nat.zero_le _) hbm
    omega

/-- The singleton points of cardinality 2q must occupy exactly two distinct
parallel planes, each containing q singleton points. -/
theorem exists_two_fiber_split {q : ℕ} [Fact q.Prime] [Fintype ι]
    (hq : 5 ≤ q) (S : Finset (Fin 3 → ZMod q))
    (p v : ι → Fin 3 → ZMod q)
    (hp : Function.Bijective (AffineMoments.partitionMap (S:=S) p v))
    (hcard : S.card = 2*q) :
    ∃ a : Normal (ZMod q), ∃ b c : ZMod q, b ≠ c ∧
      fiberCount S (normal a) b=q ∧ fiberCount S (normal a) c=q ∧
      ∀ x, x ≠ b → x ≠ c → fiberCount S (normal a) x=0 := by
  classical
  by_contra hn
  apply not_all_pair_formulas hq S hcard
  intro a
  let c := fiberCount S (normal a)
  have hsum : ∑ b, c b=2*q := by rw [fiber_sum,hcard]
  rw [ordered_pairs_fiber_formula]
  by_cases hz : c 0 % q = 0
  · have hd (x : ZMod q) : q ∣ c x := by
      apply Nat.dvd_of_mod_eq_zero
      rw [prime_fiber_mod_eq S p v hp (normal a) x 0,hz]
    rcases two_fibers_or_one c q (by omega) hsum hd with ⟨b,hb,hother⟩ | ⟨b,d,hbd,hb,hd,ho⟩
    · refine ⟨4,?_⟩
      change (∑ x, c x*(c x-1)) = _
      rw [Finset.sum_eq_single b (fun x _ hx => by simp [hother x hx]) (by simp),hb]
      have ht : q-1+1=q := by omega
      have ht' : 2*q-1+1=2*q := by omega
      nlinarith
    · exact (hn ⟨a,b,d,hbd,hb,hd,ho⟩).elim
  · exact positive_residue_pair_formula c q (c 0 % q) (by omega) (ZMod.card q) hsum
      (fun b => prime_fiber_mod_eq S p v hp (normal a) b 0) (by omega)


/-- A degree-limited moment condition on a layer of a two-plane split. -/
theorem layer_moment_zero [Nonempty σ] [Fintype ι]
    (S : Finset (σ → K)) (p v : ι → σ → K)
    (hp : Function.Bijective (AffineMoments.partitionMap (S:=S) p v))
    (u : σ → K) (a b : K) (hab : a ≠ b)
    (hcover : ∀ x ∈ S, dot u x = a ∨ dot u x = b)
    (f : MvPolynomial σ K) (hf : f.totalDegree+1 < Fintype.card K-1) :
    ∑ x ∈ S.filter (fun x => dot u x=a), eval x f = 0 := by
  classical
  let g := linearPoly u - C b
  have hg : g.totalDegree ≤ 1 :=
    (totalDegree_sub _ _).trans (by simpa using linearPoly_degree u)
  have hfg : (g*f).totalDegree < Fintype.card K-1 :=
    (totalDegree_mul _ _).trans_lt (by omega)
  have hsum := AffineMoments.singleton_polynomial_moment_zero S p v hp (g*f) hfg
  have he (x : σ → K) (hx : x ∈ S) : eval x (g*f) =
      if dot u x=a then (a-b)*eval x f else 0 := by
    rcases hcover x hx with h | h
    · simp [g,linearPoly_eval,h]
    · simp [g,linearPoly_eval,h,hab.symm]
  rw [Finset.sum_congr rfl he,← Finset.sum_filter,← Finset.mul_sum] at hsum
  exact (mul_eq_zero.mp hsum).resolve_left (sub_ne_zero.mpr hab)

/-- A polynomial vanishing simultaneously on a whole line and separating
a point outside it. -/
theorem separates_whole_line {a b x : σ → K} (hab : a ≠ b)
    (hx : ¬ ∃ t : K, x = fun i => a i + t * (b i - a i)) :
    ∃ f : MvPolynomial σ K, f.totalDegree ≤ 1 ∧
      (∀ t : K, eval (fun i => a i+t*(b i-a i)) f = 0) ∧ eval x f ≠ 0 := by
  classical
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hab
  have hbi : b i-a i ≠ 0 := sub_ne_zero.mpr (Ne.symm hi)
  let t : K := (x i-a i)/(b i-a i)
  obtain ⟨j,hj⟩ : ∃ j, x j ≠ a j+t*(b j-a j) :=
    Function.ne_iff.mp fun he => hx ⟨t,he⟩
  let f : MvPolynomial σ K :=
    C (b i-a i)*(X j-C (a j))-C (b j-a j)*(X i-C (a i))
  have hdeg (k : σ) : (X k-C (a k)).totalDegree ≤ 1 :=
    (totalDegree_sub _ _).trans (by simp)
  have hdeg' (c : K) (k : σ) : (C c*(X k-C (a k))).totalDegree ≤ 1 :=
    (totalDegree_mul _ _).trans (by simpa using hdeg k)
  refine ⟨f,(totalDegree_sub _ _).trans (max_le (hdeg' _ _) (hdeg' _ _)),?_,?_⟩
  · intro t'
    simp [f]
    ring
  · intro he
    have he' : (b i-a i)*(x j-a j) = (b j-a j)*(x i-a i) := by
      simpa [f,sub_eq_zero] using he
    apply hj
    dsimp [t]
    field_simp [hbi]
    linear_combination he'

/-- If a polynomial already separates x from a subset U, individual linear
factors extend it to all other members of T. -/
theorem extend_separator (T U : Finset (σ → K)) (x : σ → K)
    (hx : x ∈ T) (hU : U ⊆ T.erase x)
    (g : MvPolynomial σ K) (hzero : ∀ y ∈ U, eval y g=0)
    (hnz : eval x g ≠ 0) :
    ∃ f : MvPolynomial σ K, f.totalDegree ≤ g.totalDegree+(T.card-1-U.card) ∧
      (∀ y ∈ T, y ≠ x → eval y f=0) ∧ eval x f ≠ 0 := by
  classical
  let R := (T.erase x) \ U
  have hR (y : R) : y.val ≠ x := (Finset.mem_erase.mp (Finset.mem_sdiff.mp y.property).1).1
  have hex : ∀ y : R, ∃ f : MvPolynomial σ K,
      f.totalDegree ≤ 1 ∧ eval y.val f=0 ∧ eval x f ≠ 0 :=
    fun y => AffineMoments.separates_point (Ne.symm (hR y))
  choose fs hfdeg hfzero hfnz using hex
  let f := g * ∏ y : R, fs y
  have hcard : R.card = T.card-1-U.card := by
    dsimp [R]
    rw [card_sdiff_of_subset hU,card_erase_of_mem hx]
  refine ⟨f,?_,?_,?_⟩
  · unfold f
    apply (totalDegree_mul _ _).trans
    apply Nat.add_le_add_left
    rw [← hcard]
    apply (totalDegree_finsetProd _ _).trans
    simpa using (Finset.sum_le_sum (s:=Finset.univ) fun y _ => hfdeg y)
  · intro y hy hyn
    by_cases hyU : y ∈ U
    · simp [f,hzero y hyU]
    · have hyR : y ∈ R := by simp [R,hy,hyn,hyU]
      have hzprod : (∏ z : R, eval y (fs z)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ (⟨y,hyR⟩ : R)) (hfzero ⟨y,hyR⟩)
      simp only [f,map_mul,map_prod,hzprod,mul_zero]
  · have hnp : (∏ z : R, eval x (fs z)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun z _ => hfnz z)
    simpa [f,mul_ne_zero_iff] using And.intro hnz hnp


/-- Any two distinct points on an affine line parameterize that same line. -/
theorem reparameterize_line {a b c d x : σ → K} (hab : a ≠ b)
    (ha : ∃ t : K, a = fun i => c i+t*(d i-c i))
    (hb : ∃ t : K, b = fun i => c i+t*(d i-c i))
    (hx : ∃ t : K, x = fun i => c i+t*(d i-c i)) :
    ∃ t : K, x = fun i => a i+t*(b i-a i) := by
  obtain ⟨ta,ha⟩ := ha
  obtain ⟨tb,hb⟩ := hb
  obtain ⟨tx,hx⟩ := hx
  have ht : tb-ta ≠ 0 := by
    intro he
    apply hab
    rw [ha,hb,sub_eq_zero.mp he]
  refine ⟨(tx-ta)/(tb-ta),?_⟩
  funext i
  rw [congrFun ha i, congrFun hb i,congrFun hx i]
  field_simp
  ring

/-- A q-point set without an entire affine line cannot have all moments
through degree q-3 zero, for any field of size q >= 5.  Five points suffice
to build the two-factor part of a separating polynomial. -/
theorem no_line_size_field_low_moments
    (T : Finset (σ → K)) (hq : 5 ≤ Fintype.card K) (hcard : T.card=Fintype.card K)
    (hno : ∀ a b : σ → K, a ≠ b →
      ¬ Finset.univ.image (fun t : K => fun i => a i+t*(b i-a i)) ⊆ T)
    (hmom : ∀ f : MvPolynomial σ K, f.totalDegree+1<Fintype.card K-1 →
      ∑ y ∈ T, eval y f=0) : False := by
  classical
  have hfinish (y : σ → K) (hy : y ∈ T) (U : Finset (σ → K))
      (hU : U ⊆ T.erase y) (hUc : U.card=4)
      (g : MvPolynomial σ K) (hg : g.totalDegree ≤ 2)
      (hzero : ∀ z ∈ U, eval z g=0) (hnz : eval y g≠0) : False := by
    obtain ⟨f,hdeg,hz,hf⟩ := extend_separator T U y hy hU g hzero hnz
    have hsmall : f.totalDegree+1<Fintype.card K-1 := by omega
    have hsum := hmom f hsmall
    rw [sum_eq_single y (fun z hz' hzy => hz z hz' hzy) (fun h => (h hy).elim)] at hsum
    exact hf hsum
  obtain ⟨a,b,ha,hb,hab⟩ := Finset.one_lt_card_iff.mp (by omega : 1<T.card)
  let L : Finset (σ → K) := Finset.univ.image (fun t : K => fun i => a i+t*(b i-a i))
  have hL : L.card=T.card := (AffineMoments.affine_line_card a b hab).trans hcard.symm
  have hsub : ¬ T ⊆ L := by
    intro hh
    exact hno a b hab (Finset.eq_of_subset_of_card_le hh hL.le).ge
  obtain ⟨x,hx,hxL⟩ := Finset.not_subset.mp hsub
  have hxoff : ¬ ∃ t : K, x=fun i => a i+t*(b i-a i) := by
    rintro ⟨t,ht⟩
    exact hxL (Finset.mem_image.mpr ⟨t,Finset.mem_univ _,ht.symm⟩)
  have hxa : x≠a := by
    intro h; exact hxoff ⟨0,by simp [h]⟩
  have hxb : x≠b := by
    intro h; exact hxoff ⟨1,by funext i; simp [h]⟩
  let R := ((T.erase a).erase b).erase x
  have hR : R.card+3=T.card := by
    dsimp [R]
    rw [card_erase_of_mem (by simp [hx,hxa,hxb]),
      card_erase_of_mem (by simp [hb,Ne.symm hab]),card_erase_of_mem ha]
    omega
  obtain ⟨c,d,hcR,hdR,hcd⟩ := Finset.one_lt_card_iff.mp (by omega : 1<R.card)
  have hc := Finset.mem_erase.mp hcR
  have hc' := Finset.mem_erase.mp hc.2
  have hc'' := Finset.mem_erase.mp hc'.2
  have hd := Finset.mem_erase.mp hdR
  have hd' := Finset.mem_erase.mp hd.2
  have hd'' := Finset.mem_erase.mp hd'.2
  have hcx := hc.1
  have hcb := hc'.1
  have hca := hc''.1
  have hcT := hc''.2
  have hdx := hd.1
  have hdb := hd'.1
  have hda := hd''.1
  have hdT := hd''.2
  -- A reusable finishing step for a product vanishing on four distinct points.
  have finish (y r s t w : σ → K) (hy : y ∈ T)
      (hr : r ∈ T) (hs : s ∈ T) (ht : t ∈ T) (hw : w ∈ T)
      (hry : r≠y) (hsy : s≠y) (hty : t≠y) (hwy : w≠y)
      (hrs : r≠s) (hrt : r≠t) (hrw : r≠w)
      (hst : s≠t) (hsw : s≠w) (htw : t≠w)
      (g : MvPolynomial σ K) (hg : g.totalDegree≤2)
      (hgr : eval r g=0) (hgs : eval s g=0) (hgt : eval t g=0) (hgw : eval w g=0)
      (hgy : eval y g≠0) : False := by
    let U : Finset (σ → K) := {r,s,t,w}
    apply hfinish y hy U _ _ g hg _ hgy
    · intro z hz
      simp only [U,mem_insert,mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> simp_all
    · simp [U,hrs,hrt,hrw,hst,hsw,htw]
    · intro z hz
      simp only [U,mem_insert,mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> assumption
  by_cases hxcd : ∃ t : K, x=fun i => c i+t*(d i-c i)
  · by_cases hacd : ∃ t : K, a=fun i => c i+t*(d i-c i)
    · have hbcd : ¬ ∃ t : K, b=fun i => c i+t*(d i-c i) :=
        fun hh => hxoff (reparameterize_line hab hacd hh hxcd)
      obtain ⟨g,hg,hgz,hgn⟩ := separates_whole_line hcd hbcd
      obtain ⟨f,hf,hfa,hfn⟩ := AffineMoments.separates_point (Ne.symm hab)
      have hgc : eval c g=0 := by simpa using hgz 0
      have hgd : eval d g=0 := by simpa using hgz 1
      obtain ⟨t,ht⟩ := hxcd
      have hgx : eval x g=0 := by rw [ht]; exact hgz t
      apply finish b a c d x hb ha hcT hdT hx hab hcb hdb hxb
        (Ne.symm hca) (Ne.symm hda) (Ne.symm hxa) hcd hcx hdx (g*f)
      · exact (totalDegree_mul _ _).trans (by omega)
      · simp [hfa]
      · simp [hgc]
      · simp [hgd]
      · simp [hgx]
      · simpa using mul_ne_zero hgn hfn
    · obtain ⟨g,hg,hgz,hgn⟩ := separates_whole_line hcd hacd
      obtain ⟨f,hf,hfb,hfn⟩ := AffineMoments.separates_point hab
      have hgc : eval c g=0 := by simpa using hgz 0
      have hgd : eval d g=0 := by simpa using hgz 1
      obtain ⟨t,ht⟩ := hxcd
      have hgx : eval x g=0 := by rw [ht]; exact hgz t
      apply finish a b c d x ha hb hcT hdT hx (Ne.symm hab) hca hda hxa
        (Ne.symm hcb) (Ne.symm hdb) (Ne.symm hxb) hcd hcx hdx (g*f)
      · exact (totalDegree_mul _ _).trans (by omega)
      · simp [hfb]
      · simp [hgc]
      · simp [hgd]
      · simp [hgx]
      · simpa using mul_ne_zero hgn hfn
  · obtain ⟨g,hg,hga,hgb,hgn⟩ := AffineMoments.separates_line hab hxoff
    obtain ⟨f,hf,hfc,hfd,hfn⟩ := AffineMoments.separates_line hcd hxcd
    apply finish x a b c d hx ha hb hcT hdT (Ne.symm hxa) (Ne.symm hxb) hcx hdx
      hab (Ne.symm hca) (Ne.symm hda) (Ne.symm hcb) (Ne.symm hdb) hcd (g*f)
    · exact (totalDegree_mul _ _).trans (by omega)
    · simp [hga]
    · simp [hgb]
    · simp [hfc]
    · simp [hfd]
    · simpa using mul_ne_zero hgn hfn

/-- New prime-field improvement: a positive singleton count is at least 3q
in affine three-space over a prime field q >= 5 if no affine line consists
entirely of singleton points. -/
theorem prime_singletons_card_ge_three_field {q : ℕ} [Fact q.Prime] [Fintype ι]
    (hq : 5 ≤ q) (S : Finset (Fin 3 → ZMod q))
    (p v : ι → Fin 3 → ZMod q)
    (hp : Function.Bijective (AffineMoments.partitionMap (S:=S) p v))
    (hS : S.Nonempty)
    (hno : ∀ a b : Fin 3 → ZMod q, a≠b →
      ¬ Finset.univ.image (fun t : ZMod q => fun i => a i+t*(b i-a i)) ⊆ S) :
    3*q ≤ S.card := by
  classical
  have h2 := AffineMoments.no_line_singletons_card_ge_twice_field S p v hp hS hno
  rw [ZMod.card] at h2
  have hdiv := AffineMoments.singleton_card_dvd S p v hp
  rw [ZMod.card] at hdiv
  obtain ⟨k,hk⟩ := hdiv
  by_contra! hlt
  have hk2 : 2≤k := by
    by_contra! hn
    have hh := Nat.mul_le_mul_left q (show k≤1 by omega)
    rw [← hk,mul_one] at hh
    omega
  have hk3 : k<3 := by
    by_contra! hn
    have hh := Nat.mul_le_mul_left q hn
    rw [← hk,Nat.mul_comm q 3] at hh
    omega
  have hc : S.card=2*q := by rw [hk,show k=2 by omega,Nat.mul_comm]
  obtain ⟨n,a,b,hab,ha,hb,hothers⟩ := exists_two_fiber_split hq S p v hp hc
  let T := S.filter fun x => dot (normal n) x=a
  have hcover (x : Fin 3 → ZMod q) (hx : x ∈ S) :
      dot (normal n) x=a ∨ dot (normal n) x=b := by
    by_contra! h
    have hz := hothers (dot (normal n) x) h.1 h.2
    have hm : x ∈ S.filter (fun y => dot (normal n) y=dot (normal n) x) :=
      Finset.mem_filter.mpr ⟨hx,rfl⟩
    have hh := Finset.card_pos.mpr ⟨x,hm⟩
    exact (Nat.ne_of_gt hh) hz
  apply no_line_size_field_low_moments T (by simpa using hq)
    (by change fiberCount S (normal n) a = Fintype.card (ZMod q); rw [ZMod.card]; exact ha)
  · intro x y hxy hsub
    exact hno x y hxy (hsub.trans (Finset.filter_subset _ _))
  · intro f hf
    exact layer_moment_zero S p v hp (normal n) a b hab hcover f hf

end FiniteGeometry.PrimeSingletons
