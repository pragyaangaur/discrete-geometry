import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.Tactic

namespace FiniteGeometry.QGraphSpectral
open Matrix Finset
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A rational-trace real symmetric matrix with cubic equation T³=5T
has trace zero. The eigenvalues are 0 and ±√5. -/
theorem trace_zero_of_cube (T : Matrix ι ι ℝ) (hT : T.IsHermitian)
    (hcube : T*T*T=(5 : ℝ) • T)
    (htrace : ∃ r : ℚ, T.trace = r) : T.trace=0 := by
  classical
  have heig (i : ι) : hT.eigenvalues i = 0 ∨
      hT.eigenvalues i = Real.sqrt 5 ∨ hT.eigenvalues i = -Real.sqrt 5 := by
    let v : ι → ℝ := ⇑(hT.eigenvectorBasis i)
    let r := hT.eigenvalues i
    have hv : v ≠ 0 := (WithLp.ofLp_eq_zero 2).ne.2 (hT.eigenvectorBasis.orthonormal.ne_zero i)
    have hv1 : T *ᵥ v = r • v := hT.mulVec_eigenvectorBasis i
    have hh := congrArg (fun A : Matrix ι ι ℝ => A *ᵥ v) hcube
    simp only [← Matrix.mulVec_mulVec,Matrix.smul_mulVec,hv1,Matrix.mulVec_smul,smul_smul] at hh
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hv
    have hj' : v j ≠ 0 := hj
    have hhj := congrFun hh j
    simp only [Pi.smul_apply,smul_eq_mul] at hhj
    have hr : r*r*r=5*r := mul_right_cancel₀ hj' (by nlinarith [hhj])
    have hfac : r*(r^2-5)=0 := by nlinarith
    rcases mul_eq_zero.mp hfac with h0 | hsq
    · exact Or.inl h0
    · right
      have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤5)
      have hp : (r-Real.sqrt 5)*(r+Real.sqrt 5)=0 := by nlinarith
      rcases mul_eq_zero.mp hp with h1 | h2
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
  let sign : ι → ℤ := fun i =>
    if hT.eigenvalues i=0 then 0 else if hT.eigenvalues i=Real.sqrt 5 then 1 else -1
  have hsqrt_pos : 0 < Real.sqrt (5:ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hv (i : ι) : hT.eigenvalues i = (sign i : ℝ)*Real.sqrt 5 := by
    rcases heig i with hh|hh|hh
    · simp [sign,hh]
    · simp [sign,hh,hsqrt_pos.ne']
    · have hn : -Real.sqrt 5≠Real.sqrt 5 := by linarith
      simp [sign,hh,hsqrt_pos.ne',hn]
  have hsum : T.trace = ((∑ i, sign i : ℤ) : ℝ)*Real.sqrt 5 := by
    rw [hT.trace_eq_sum_eigenvalues]
    simp_rw [hv]
    change (∑ i, (sign i : ℝ)*Real.sqrt 5) = _
    rw [← Finset.sum_mul]
    norm_cast
  obtain ⟨r,hr⟩ := htrace
  let z : ℤ := ∑ i, sign i
  by_cases hz : z=0
  · simpa [z, hz] using hsum
  · have hzr : (z:ℝ)≠0 := by exact_mod_cast hz
    have hsq : Real.sqrt (5:ℝ) = (r:ℝ)/(z:ℝ) := by
      apply (eq_div_iff hzr).mpr
      rw [mul_comm]
      exact hsum.symm.trans hr
    have hi : Irrational (Real.sqrt (5:ℝ)) := by norm_num
    exact (hi ⟨r/(z:ℚ),by push_cast; exact hsq.symm⟩).elim


theorem trace_zero_of_scaled_cube (T : Matrix ι ι ℝ) (hT : T.IsHermitian)
    (c : ℚ) (hc : c≠0) (hcube : T*T*T=(5*(c:ℝ)^2) • T)
    (htrace : ∃ r : ℚ, T.trace=r) : T.trace=0 := by
  let U : Matrix ι ι ℝ := ((c:ℝ)⁻¹) • T
  have hcr : (c:ℝ)≠0 := by exact_mod_cast hc
  have hU : U.IsHermitian := by
    unfold Matrix.IsHermitian at *
    ext i j
    have hh := congrFun (congrFun hT i) j
    simpa [U] using congrArg (fun x : ℝ => (c:ℝ)⁻¹*x) hh
  have hcU : U*U*U=(5:ℝ) • U := by
    unfold U
    simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,hcube]
    congr 1
    field_simp
  obtain ⟨r,hr⟩ := htrace
  have htrU : ∃ s : ℚ, U.trace=s := by
    refine ⟨c⁻¹*r,?_⟩
    rw [show U = ((c:ℝ)⁻¹) • T from rfl,Matrix.trace_smul,hr]
    push_cast; rfl
  have hz := trace_zero_of_cube U hU hcU htrU
  rw [show U = ((c:ℝ)⁻¹) • T from rfl,Matrix.trace_smul,smul_eq_mul,mul_eq_zero] at hz
  exact hz.resolve_left (inv_ne_zero hcr)

def allOnes : Matrix ι ι ℝ := fun _ _ => 1

theorem ones_squared :
    (allOnes : Matrix ι ι ℝ)*allOnes = (Fintype.card ι : ℝ) • allOnes := by
  ext i j
  simp [allOnes,Matrix.mul_apply]

theorem ones_trace : (allOnes : Matrix ι ι ℝ).trace = (Fintype.card ι : ℝ) := by
  simp [Matrix.trace,allOnes]

/-- The matrix identity forced by the five-dimensional regular q-graph
counting argument is spectrally impossible over every q >= 2. -/
theorem no_regular_five_matrix (q : ℕ) (hq : 2≤q)
    (hcard : Fintype.card ι=q^4+q^3+q^2+q+1)
    (A : Matrix ι ι ℝ) (ha : A.IsHermitian)
    (hdiag : ∀ i, A i i=1)
    (hrow : A*allOnes=( (q:ℝ)^2+q+1) • allOnes)
    (hcol : allOnes*A=( (q:ℝ)^2+q+1) • allOnes)
    (hsq : A*A=((q:ℝ)^2) • (1 : Matrix ι ι ℝ)+(q:ℝ) • A+allOnes) : False := by
  classical
  let u : ℝ := q
  let v : ℝ := Fintype.card ι
  let b : ℝ := 2*(u^2+u+1)-u
  let J : Matrix ι ι ℝ := allOnes
  let B : Matrix ι ι ℝ := (2:ℝ) • A-u • (1:Matrix ι ι ℝ)
  let T : Matrix ι ι ℝ := v • B-b • J
  have hv : v=u^4+u^3+u^2+u+1 := by
    dsimp [v,u]
    exact_mod_cast hcard
  have hu : 2≤u := by change (2:ℝ)≤(q:ℝ); exact_mod_cast hq
  have hvpos : 0<v := by rw [hv]; positivity
  have hJ : J*J=v • J := ones_squared
  have hBJ : B*J=b • J := by
    simp [B,J,b,u,sub_mul,Matrix.smul_mul,hrow,smul_smul]
    module
  have hJB : J*B=b • J := by
    simp [B,J,b,u,mul_sub,Matrix.mul_smul,hcol,smul_smul]
    module
  have hBs : B*B=(5*u^2) • (1:Matrix ι ι ℝ)+(4:ℝ) • J := by
    simp [B,J,u,sub_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul,hsq,smul_smul,smul_add]
    module
  have hb2 : b^2=5*u^2+4*v := by
    rw [hv]
    dsimp [b]
    ring
  have hTJ : T*J=0 := by
    simp [T,sub_mul,Matrix.smul_mul,hBJ,hJ,smul_smul,mul_comm]
  have hJT : J*T=0 := by
    simp [T,mul_sub,Matrix.mul_smul,hJB,hJ,smul_smul,mul_comm]
  have hTs : T*T=(5*u^2*v^2) • (1:Matrix ι ι ℝ)-(5*u^2*v) • J := by
    have he : v*v*4-v*b*b=-(5*u^2*v) := by nlinarith [congrArg (fun x : ℝ => v*x) hb2]
    simp [T,sub_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul,hBs,hBJ,hJB,hJ,smul_smul,smul_add]
    rw [hv]
    module
  have hcube : T*T*T=(5*(u*v)^2) • T := by
    rw [hTs,sub_mul,Matrix.smul_mul,Matrix.smul_mul,one_mul,hJT,smul_zero,sub_zero]
    congr 1
    ring
  have hT : T.IsHermitian := by
    unfold Matrix.IsHermitian at *
    ext i j
    have hh := congrFun (congrFun ha i) j
    have hh' : A j i=A i j := by simpa using hh
    simp [T,B,J,allOnes,hh',Matrix.one_apply,eq_comm]
  have htraceA : A.trace = v := by simp [Matrix.trace,hdiag,v]
  have htraceT : T.trace=v*(2-u)*v-b*v := by
    simp [T,B,J,Matrix.trace_sub,Matrix.trace_smul,htraceA,Matrix.trace_one,ones_trace,v]
    ring
  have hz : T.trace=0 := by
    have hq0 : (q:ℚ)≠0 := by exact_mod_cast (show q≠0 by omega)
    have hv0 : (Fintype.card ι:ℚ)≠0 := by exact_mod_cast (show Fintype.card ι ≠ 0 by rw [hcard]; positivity)
    apply trace_zero_of_scaled_cube T hT ((q:ℚ)*Fintype.card ι) (mul_ne_zero hq0 hv0)
    · push_cast
      exact hcube
    · refine ⟨(Fintype.card ι : ℚ)*(2-q)*Fintype.card ι-(2*((q:ℚ)^2+q+1)-q)*Fintype.card ι,?_⟩
      rw [htraceT]
      push_cast
      rfl
  have hb : 0<b := by dsimp [b]; nlinarith
  have hneg : v*(2-u)*v-b*v<0 := by
    have hn : v*(2-u)*v≤0 := by
      apply mul_nonpos_of_nonpos_of_nonneg
      · exact mul_nonpos_of_nonneg_of_nonpos hvpos.le (by linarith)
      · exact hvpos.le
    have hp : 0<b*v := mul_pos hb hvpos
    linarith
  linarith [htraceT,hz]


noncomputable section Geometry

open Module Projectivization
variable {K : Type*} [Field K] [Fintype K]

abbrev V (K : Type*) := Fin 5 → K
abbrev Pt (K : Type*) [Field K] := Projectivization K (V K)

local instance : Fintype (Pt K) := Fintype.ofFinite _
local instance : DecidableEq (Pt K) := Classical.decEq _

/-- Number of points of an r-dimensional vector space. -/
def pointNumber (q r : ℕ) : ℕ := ∑ i ∈ range r, q^i

noncomputable def points (W : Submodule K (V K)) : Finset (Pt K) := by
  classical
  exact univ.filter fun p => p.submodule ≤ W

theorem mem_points (W : Submodule K (V K)) (p : Pt K) :
    p ∈ points W ↔ p.submodule ≤ W := by
  simp [points]

theorem points_card (W : Submodule K (V K)) :
    (points W).card = pointNumber (Fintype.card K) (finrank K W) := by
  classical
  letI : Fintype (Projectivization K W) := Fintype.ofFinite _
  let f : Projectivization K W → Pt K :=
    Projectivization.map W.subtype W.subtype_injective
  have hf : Function.Injective f := Projectivization.map_injective _ _
  have he : points W = univ.image f := by
    ext p
    rw [mem_points,Finset.mem_image]
    constructor
    · intro hp
      have hm : p.rep ∈ W := by
        have hle := hp
        rw [Projectivization.submodule_eq] at hle
        exact hle (Submodule.mem_span_singleton_self p.rep)
      let r : W := ⟨p.rep,hm⟩
      have hr : r ≠ 0 := fun h => p.rep_ne_zero (congrArg Subtype.val h)
      refine ⟨Projectivization.mk K r hr,mem_univ _,?_⟩
      rw [show f _ = Projectivization.map W.subtype W.subtype_injective (Projectivization.mk K r hr) from rfl,
        Projectivization.map_mk]
      exact p.mk_rep
    · rintro ⟨r,_,rfl⟩
      rw [← r.mk_rep]
      change (Projectivization.map W.subtype W.subtype_injective _).submodule ≤ W
      rw [Projectivization.map_mk,Projectivization.submodule_mk,Submodule.span_singleton_le_iff_mem]
      exact r.rep.property
  rw [he,Finset.card_image_of_injective _ hf,Finset.card_univ,← Nat.card_eq_fintype_card]
  simpa [pointNumber,Nat.card_eq_fintype_card] using
    (Projectivization.card_of_finrank K W (rfl : finrank K W=finrank K W))

theorem pointNumber_mono (q : ℕ) {a b : ℕ} (h : a≤b) : pointNumber q a≤pointNumber q b := by
  unfold pointNumber
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) (fun _ _ _ => Nat.zero_le _)

theorem pointNumber_one (q : ℕ) : pointNumber q 1=1 := by simp [pointNumber]
theorem pointNumber_two (q : ℕ) : pointNumber q 2=q+1 := by simp [pointNumber,sum_range_succ,add_comm]
theorem pointNumber_three (q : ℕ) : pointNumber q 3=q^2+q+1 := by
  simp [pointNumber,sum_range_succ]; ring

theorem point_count :
    Fintype.card (Pt K)=(Fintype.card K)^4+(Fintype.card K)^3+
      (Fintype.card K)^2+Fintype.card K+1 := by
  rw [← Nat.card_eq_fintype_card,Projectivization.card_of_finrank K (V K) (by simp [V] : finrank K (V K)=5)]
  simp [sum_range_succ,Nat.card_eq_fintype_card]
  ring

def RegularFive (N : Pt K → Submodule K (V K)) : Prop :=
  ∀ p, p.submodule ≤ N p ∧ finrank K (N p)=3 ∧
    ∀ q, q.submodule ≤ N p ↔ p.submodule ≤ N q

theorem intersection_rank_one (A B : Submodule K (V K))
    (hA : finrank K A=3) (hB : finrank K B=3) :
    1≤finrank K (A⊓B : Submodule K (V K)) := by
  have hh := Submodule.finrank_sup_add_finrank_inf_eq A B
  rw [hA,hB] at hh
  have hb := Submodule.finrank_le (A⊔B)
  simp [V] at hb
  by_contra! hn
  have h0 : finrank K (A⊓B : Submodule K (V K))=0 := by omega
  rw [h0,add_zero] at hh
  rw [hh] at hb
  omega

theorem intersection_rank_two (A B : Submodule K (V K)) {p q : Pt K}
    (hpq : p≠q) (hp : p.submodule≤A⊓B) (hq : q.submodule≤A⊓B) :
    2≤finrank K (A⊓B : Submodule K (V K)) := by
  by_contra! hh
  have hp' := Submodule.finrank_mono hp
  have hq' := Submodule.finrank_mono hq
  rw [Projectivization.finrank_submodule] at hp' hq'
  have he₁ : p.submodule=(A⊓B : Submodule K (V K)) :=
    Submodule.eq_of_le_of_finrank_le hp (by rw [Projectivization.finrank_submodule]; omega)
  have he₂ : q.submodule=(A⊓B : Submodule K (V K)) :=
    Submodule.eq_of_le_of_finrank_le hq (by rw [Projectivization.finrank_submodule]; omega)
  exact hpq (Projectivization.submodule_injective (he₁.trans he₂.symm))


noncomputable def adjNat (N : Pt K → Submodule K (V K)) (p q : Pt K) : ℕ := by
  classical
  exact if q.submodule≤N p then 1 else 0

noncomputable def common (N : Pt K → Submodule K (V K)) (p q : Pt K) : ℕ :=
  (points (N p⊓N q : Submodule K (V K))).card

theorem adj_sum (N : Pt K → Submodule K (V K)) (h : RegularFive N) (p : Pt K) :
    ∑ q : Pt K, adjNat N p q = (Fintype.card K)^2+Fintype.card K+1 := by
  classical
  have hc := points_card (N p)
  rw [(h p).2.1,pointNumber_three] at hc
  simpa [adjNat,points] using hc

theorem common_eq_sum (N : Pt K → Submodule K (V K)) (h : RegularFive N) (p q : Pt K) :
    common N p q = ∑ r : Pt K, adjNat N p r * adjNat N r q := by
  classical
  unfold common
  rw [show (points (N p⊓N q : Submodule K (V K))).card =
      ∑ r : Pt K, if r.submodule≤N p ∧ r.submodule≤N q then 1 else 0 by simp [points,le_inf_iff]]
  apply Finset.sum_congr rfl
  intro r hr
  rw [(h q).2.2 r]
  unfold adjNat
  split <;> split <;> simp_all

theorem common_sum (N : Pt K → Submodule K (V K)) (h : RegularFive N) (p : Pt K) :
    ∑ q : Pt K, common N p q = ((Fintype.card K)^2+Fintype.card K+1)^2 := by
  classical
  simp_rw [common_eq_sum N h]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum,adj_sum N h,← Finset.sum_mul,adj_sum N h,pow_two]

noncomputable def lowerCommon (N : Pt K → Submodule K (V K)) (p q : Pt K) : ℕ := by
  classical
  exact 1+Fintype.card K*adjNat N p q+(Fintype.card K)^2*(if p=q then 1 else 0)

theorem lower_common_le (N : Pt K → Submodule K (V K)) (h : RegularFive N)
    (p q : Pt K) : lowerCommon N p q≤common N p q := by
  classical
  unfold lowerCommon common adjNat
  rw [points_card]
  by_cases he : p=q
  · subst q
    rw [inf_idem,(h p).2.1,pointNumber_three]
    simp [(h p).1]
    omega
  by_cases ha : q.submodule≤N p
  · have hpq := (h p).2.2 q |>.mp ha
    have hdim := intersection_rank_two (N p) (N q) he
      (le_inf (h p).1 hpq) (le_inf ha (h q).1)
    have hc := pointNumber_mono (Fintype.card K) hdim
    rw [pointNumber_two] at hc
    simpa [he,ha,Nat.add_comm] using hc
  · have hdim := intersection_rank_one (N p) (N q) (h p).2.1 (h q).2.1
    have hc := pointNumber_mono (Fintype.card K) hdim
    rw [pointNumber_one] at hc
    simpa [he,ha] using hc

theorem lower_common_sum (N : Pt K → Submodule K (V K)) (h : RegularFive N)
    (p : Pt K) :
    ∑ q : Pt K, lowerCommon N p q = ((Fintype.card K)^2+Fintype.card K+1)^2 := by
  classical
  unfold lowerCommon
  simp_rw [Finset.sum_add_distrib,← Finset.mul_sum,adj_sum N h]
  simp [point_count]
  ring

theorem common_exact (N : Pt K → Submodule K (V K)) (h : RegularFive N)
    (p q : Pt K) : common N p q=lowerCommon N p q := by
  classical
  apply le_antisymm _ (lower_common_le N h p q)
  by_contra! hn
  have hh := Finset.sum_lt_sum (s:=Finset.univ) (fun y _ => lower_common_le N h p y)
    ⟨q,Finset.mem_univ q,hn⟩
  rw [common_sum N h,lower_common_sum N h] at hh
  omega

noncomputable def adjMatrix (N : Pt K → Submodule K (V K)) : Matrix (Pt K) (Pt K) ℝ :=
  fun p q => (adjNat N p q : ℝ)

theorem no_regular_five : ¬ ∃ N : Pt K → Submodule K (V K), RegularFive N := by
  classical
  rintro ⟨N,h⟩
  let q := Fintype.card K
  let A := adjMatrix N
  have hq : 2≤q := Fintype.one_lt_card
  apply no_regular_five_matrix q hq (point_count (K:=K)) A
  · unfold Matrix.IsHermitian
    ext p r
    have hs := (h p).2.2 r
    simp [A,adjMatrix,adjNat,hs]
  · intro p
    simp [A,adjMatrix,adjNat,(h p).1]
  · ext p r
    simp [A,adjMatrix,allOnes,Matrix.mul_apply]
    exact_mod_cast adj_sum N h p
  · ext p r
    have hsym (x : Pt K) : adjNat N x r=adjNat N r x := by
      simp [adjNat,(h r).2.2 x]
    simp [A,adjMatrix,allOnes,Matrix.mul_apply,hsym]
    exact_mod_cast adj_sum N h r
  · ext p r
    have hh := common_eq_sum N h p r
    rw [common_exact N h] at hh
    simp only [A,adjMatrix,Matrix.mul_apply,allOnes,Matrix.add_apply,Matrix.smul_apply,
      Matrix.one_apply,smul_eq_mul]
    norm_cast
    simpa [lowerCommon,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using hh.symm

end Geometry

end FiniteGeometry.QGraphSpectral
