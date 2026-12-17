import DiscreteGeometry.DimHullLower

/-!
# Hull volumes of `k + 2` points in `ℝ^k` with one affine relation

Let `q₀, …, q_{k+1}` be points of `ℝ^k` with an affine relation `∑ λᵥ qᵥ = 0`, `∑ λᵥ = 0`, such
that every affine relation is a multiple of `λ`. Then the simplices `Sᵥ = conv{q_w : w ≠ v}` with
`λᵥ > 0` cover the hull of all the points, and two of them meet in a null set. So the hull volume
is the sum of their volumes (`circuit_volume`). This is the two-triangulation lemma used for
item 12 (and, with a different proof, in item 7).

* `mem_hull_range`: a point of the hull of finitely many points is a convex combination of them.
* `hull_subset_union`: the covering.
* `inter_subset_span`: two of the simplices meet inside the affine span of `k` of the points.
* `circuit_volume`: the volume formula.
* `chain_simplex`, `volume_chain`, `chain_indep`: points `x₀, …, x_k` whose consecutive
  differences are the columns of a matrix `C` span a simplex of volume `|det C| / k!`, and they
  are affinely independent when `det C ≠ 0`.
-/

open MeasureTheory Set

namespace DiscreteGeometry.Dim

attribute [local instance] Classical.propDecidable

variable {k : ℕ}

lemma mem_hull_range {ι : Type*} [Fintype ι] {q : ι → (Fin k → ℝ)} {x : Fin k → ℝ} :
    x ∈ convexHull ℝ (range q) ↔
      ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • q i = x := by
  constructor
  · intro hx
    rw [convexHull_range_eq_exists_affineCombination] at hx
    obtain ⟨s, w, hw0, hw1, rfl⟩ := hx
    refine ⟨fun i => if i ∈ s then w i else 0, fun i => ?_, ?_, ?_⟩
    · show 0 ≤ (if i ∈ s then w i else 0)
      split_ifs with h
      · exact hw0 i h
      · exact le_rfl
    · rw [Finset.sum_ite_mem, Finset.univ_inter, hw1]
    · rw [Finset.affineCombination_eq_linear_combination s q w hw1]
      simp_rw [ite_smul, zero_smul]
      rw [Finset.sum_ite_mem, Finset.univ_inter]
  · rintro ⟨w, hw0, hw1, rfl⟩
    exact (convex_convexHull ℝ _).sum_mem (fun i _ => hw0 i) hw1
      (fun i _ => subset_convexHull ℝ _ (mem_range_self i))

/-- The simplex of the points other than `qᵥ`. -/
def simp' (q : Fin (k + 2) → (Fin k → ℝ)) (v : Fin (k + 2)) : Set (Fin k → ℝ) :=
  convexHull ℝ (range (q ∘ v.succAbove))

lemma mem_simp' {q : Fin (k + 2) → (Fin k → ℝ)} {v : Fin (k + 2)} {x : Fin k → ℝ} :
    x ∈ simp' q v ↔ ∃ w : Fin (k + 2) → ℝ, (∀ i, 0 ≤ w i) ∧ w v = 0 ∧ ∑ i, w i = 1 ∧
      ∑ i, w i • q i = x := by
  rw [simp', mem_hull_range]
  constructor
  · rintro ⟨w, hw0, hw1, rfl⟩
    refine ⟨Fin.insertNth v 0 w, fun i => ?_, by simp, ?_, ?_⟩
    · by_cases hi : i = v
      · subst hi; simp
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
        simp [hw0 j]
    · rw [Fin.sum_univ_succAbove _ v]; simp [hw1]
    · rw [Fin.sum_univ_succAbove _ v]; simp
  · rintro ⟨w, hw0, hwv, hw1, rfl⟩
    refine ⟨w ∘ v.succAbove, fun i => hw0 _, ?_, ?_⟩
    · rw [Fin.sum_univ_succAbove _ v, hwv, zero_add] at hw1; exact hw1
    · rw [Fin.sum_univ_succAbove (fun i => w i • q i) v, hwv, zero_smul, zero_add]; rfl

lemma simp'_subset (q : Fin (k + 2) → (Fin k → ℝ)) (v : Fin (k + 2)) :
    simp' q v ⊆ convexHull ℝ (range q) :=
  convexHull_mono (range_comp_subset_range _ _)

/-- **Covering.** The simplices `Sᵥ` with `λᵥ > 0` cover the hull. -/
theorem hull_subset_union (q : Fin (k + 2) → (Fin k → ℝ)) (lam : Fin (k + 2) → ℝ)
    (hsum : ∑ i, lam i = 0) (hrel : ∑ i, lam i • q i = 0) (hpos : ∃ v, 0 < lam v) :
    convexHull ℝ (range q) ⊆ ⋃ v ∈ Finset.univ.filter (fun v => 0 < lam v), simp' q v := by
  intro x hx
  obtain ⟨w, hw0, hw1, rfl⟩ := mem_hull_range.mp hx
  set P := Finset.univ.filter (fun v => 0 < lam v)
  have hP : P.Nonempty := by
    obtain ⟨v, hv⟩ := hpos; exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
  obtain ⟨v, hvP, hvmin⟩ := P.exists_min_image (fun v => w v / lam v) hP
  have hlv : 0 < lam v := (Finset.mem_filter.mp hvP).2
  set c := w v / lam v
  refine mem_biUnion hvP (mem_simp'.mpr ⟨fun i => w i - c * lam i, fun i => ?_, ?_, ?_, ?_⟩)
  · by_cases hi : 0 < lam i
    · have := hvmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
      rw [le_div_iff₀ hi] at this
      linarith
    · have hc : 0 ≤ c := div_nonneg (hw0 v) hlv.le
      push Not at hi
      nlinarith [hw0 i]
  · simp only [c]; field_simp; ring
  · rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, mul_zero, sub_zero, hw1]
  · simp_rw [sub_smul, mul_smul]
    rw [Finset.sum_sub_distrib, ← Finset.smul_sum, hrel, smul_zero, sub_zero]

/-- Two simplices with `λᵥ, λᵥ' > 0` meet in the hull of the other points. -/
theorem inter_subset_hull (q : Fin (k + 2) → (Fin k → ℝ)) (lam : Fin (k + 2) → ℝ)
    (huniq : ∀ ρ : Fin (k + 2) → ℝ, ∑ i, ρ i = 0 → ∑ i, ρ i • q i = 0 → ∃ c : ℝ, ρ = c • lam)
    {v v' : Fin (k + 2)} (hv : 0 < lam v) (hv' : 0 < lam v') :
    simp' q v ∩ simp' q v' ⊆ convexHull ℝ (q '' {i | i ≠ v ∧ i ≠ v'}) := by
  rintro x ⟨hx, hx'⟩
  obtain ⟨α, hα0, hαv, hα1, rfl⟩ := mem_simp'.mp hx
  obtain ⟨β, hβ0, hβv, hβ1, hβx⟩ := mem_simp'.mp hx'
  obtain ⟨c, hc⟩ := huniq (α - β) (by simp [Finset.sum_sub_distrib, hα1, hβ1])
    (by simp_rw [Pi.sub_apply, sub_smul]; rw [Finset.sum_sub_distrib, hβx, sub_self])
  have h1 := congrFun hc v
  have h2 := congrFun hc v'
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hαv, hβv] at h1 h2
  have hc0 : c = 0 := by
    have := hβ0 v
    have : c ≤ 0 := by nlinarith
    have := hα0 v'
    have : 0 ≤ c := by nlinarith
    linarith
  have hαv' : α v' = 0 := by rw [hc0] at h2; linarith
  have hsum : ∑ i, α i • q i = ∑ i ∈ Finset.univ.filter (fun i => i ≠ v ∧ i ≠ v'), α i • q i := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rfl
    · push Not at h
      by_cases hi : i = v
      · rw [hi, hαv, zero_smul]
      · rw [h hi, hαv', zero_smul]
  have hsum1 : ∑ i ∈ Finset.univ.filter (fun i => i ≠ v ∧ i ≠ v'), α i = 1 := by
    rw [← hα1, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rfl
    · push Not at h
      by_cases hi : i = v
      · rw [hi, hαv]
      · rw [h hi, hαv']
  rw [hsum]
  exact (convex_convexHull ℝ _).sum_mem (fun i _ => hα0 i) hsum1
    (fun i hi => subset_convexHull ℝ _ ⟨i, (Finset.mem_filter.mp hi).2, rfl⟩)

/-- The hull of `k` points of `ℝ^k` is a null set. -/
lemma volume_hull_small (q : Fin (k + 2) → (Fin k → ℝ)) (v v' : Fin (k + 2)) (h : v ≠ v') :
    volume (convexHull ℝ (q '' {i | i ≠ v ∧ i ≠ v'})) = 0 := by
  have hcard : ({i | i ≠ v ∧ i ≠ v'} : Set (Fin (k + 2))).encard ≤ Module.finrank ℝ (Fin k → ℝ) := by
    rw [Module.finrank_fin_fun]
    have : ({i | i ≠ v ∧ i ≠ v'} : Set (Fin (k + 2)))
        = ((Finset.univ.filter fun i => i ≠ v ∧ i ≠ v' : Finset (Fin (k + 2))) : Set _) := by
      ext i; simp
    rw [this, Set.encard_coe_eq_coe_finsetCard]
    have hc : (Finset.univ.filter fun i => i ≠ v ∧ i ≠ v' : Finset (Fin (k + 2)))
        = (Finset.univ.erase v).erase v' := by
      ext i; simp [and_comm]
    rw [hc, Finset.card_erase_of_mem (by simp [Ne.symm h]), Finset.card_erase_of_mem
      (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    norm_num
  have hne := affineSpan_image_ne_top_of_encard_le_finrank ℝ hcard q
  exact measure_mono_null (convexHull_subset_affineSpan _)
    (Measure.addHaar_affineSubspace volume _ hne)

/-- **The circuit volume formula.** -/
theorem circuit_volume (q : Fin (k + 2) → (Fin k → ℝ)) (lam : Fin (k + 2) → ℝ)
    (hsum : ∑ i, lam i = 0) (hrel : ∑ i, lam i • q i = 0) (hpos : ∃ v, 0 < lam v)
    (huniq : ∀ ρ : Fin (k + 2) → ℝ, ∑ i, ρ i = 0 → ∑ i, ρ i • q i = 0 → ∃ c : ℝ, ρ = c • lam) :
    volume (convexHull ℝ (range q))
      = ∑ v ∈ Finset.univ.filter (fun v => 0 < lam v), volume (simp' q v) := by
  set P := Finset.univ.filter (fun v => 0 < lam v)
  have hcomp : ∀ v, IsCompact (simp' q v) := fun v =>
    (finite_range _).isCompact_convexHull ℝ
  have hU : volume (⋃ v ∈ P, simp' q v) = ∑ v ∈ P, volume (simp' q v) := by
    refine measure_biUnion_finset₀ ?_ fun v _ => (hcomp v).isClosed.measurableSet.nullMeasurableSet
    intro v hv v' hv' hne
    have h1 : 0 < lam v := (Finset.mem_filter.mp hv).2
    have h2 : 0 < lam v' := (Finset.mem_filter.mp hv').2
    exact measure_mono_null (inter_subset_hull q lam huniq h1 h2) (volume_hull_small q v v' hne)
  refine le_antisymm ((measure_mono (hull_subset_union q lam hsum hrel hpos)).trans hU.le) ?_
  rw [← hU]
  exact measure_mono (iUnion₂_subset fun v _ => simp'_subset q v)

/-! ### Chains -/

/-- The upper unitriangular matrix of ones. -/
def upperOnes (k : ℕ) : Matrix (Fin k) (Fin k) ℝ := fun a b => if a ≤ b then 1 else 0

lemma det_upperOnes (k : ℕ) : (upperOnes k).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · simp [upperOnes]
  · intro a b hab
    simp only [upperOnes, id] at hab ⊢
    rw [ite_eq_right_iff]
    intro h; exact absurd h (not_le.mpr hab)

/-- Telescoping along a chain. -/
lemma chain_sum (x : Fin (k + 1) → (Fin k → ℝ)) (C : Matrix (Fin k) (Fin k) ℝ)
    (hC : ∀ m : Fin k, ∀ j, x m.succ j - x m.castSucc j = C j m) (i : Fin (k + 1)) :
    x i = x 0 + fun j => ∑ m ∈ Finset.univ.filter (fun m : Fin k => m.castSucc < i), C j m := by
  induction i using Fin.induction with
  | zero => funext j; simp
  | succ m ih =>
    funext j
    have h1 := hC m j
    have h2 := congrFun ih j
    simp only [Pi.add_apply] at h2 ⊢
    have hs : Finset.univ.filter (fun m' : Fin k => m'.castSucc < m.succ)
        = insert m (Finset.univ.filter (fun m' : Fin k => m'.castSucc < m.castSucc)) := by
      ext m'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.lt_def,
        Fin.val_castSucc, Fin.val_succ]
      constructor
      · intro h; by_cases hm : m' = m
        · exact Or.inl hm
        · right; have : (m' : ℕ) ≠ m := fun e => hm (Fin.ext e); omega
      · rintro (rfl | h) <;> omega
    rw [hs, Finset.sum_insert (by simp)]
    linarith

lemma chain_col (x : Fin (k + 1) → (Fin k → ℝ)) (C : Matrix (Fin k) (Fin k) ℝ)
    (hC : ∀ m : Fin k, ∀ j, x m.succ j - x m.castSucc j = C j m) (m : Fin k) :
    x m.succ = x 0 + fun j => (C * upperOnes k) j m := by
  rw [chain_sum x C hC m.succ]
  congr 1
  funext j
  rw [Matrix.mul_apply]
  simp only [upperOnes, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  congr 1

/-- A chain spans the simplex with apex `x₀` and edge matrix `C · U`. -/
lemma chain_simplex (x : Fin (k + 1) → (Fin k → ℝ)) (C : Matrix (Fin k) (Fin k) ℝ)
    (hC : ∀ m : Fin k, ∀ j, x m.succ j - x m.castSucc j = C j m) :
    range x = simplexV (x 0) (C * upperOnes k) := by
  ext y
  simp only [simplexV, mem_insert_iff, mem_range]
  constructor
  · rintro ⟨i, rfl⟩
    induction i using Fin.cases with
    | zero => exact Or.inl rfl
    | succ m => exact Or.inr ⟨m, (chain_col x C hC m).symm⟩
  · rintro (rfl | ⟨m, rfl⟩)
    · exact ⟨0, rfl⟩
    · exact ⟨m.succ, chain_col x C hC m⟩

/-- **Volume of a chain simplex.** -/
theorem volume_chain (x : Fin (k + 1) → (Fin k → ℝ)) (C : Matrix (Fin k) (Fin k) ℝ)
    (hC : ∀ m : Fin k, ∀ j, x m.succ j - x m.castSucc j = C j m) :
    volume (convexHull ℝ (range x)) = ENNReal.ofReal (|C.det| / k.factorial) := by
  rw [chain_simplex x C hC, volume_simplex, Matrix.det_mul, det_upperOnes, mul_one]

/-- **A simplex with `det V ≠ 0` is affinely independent.** -/
theorem simplex_indep (x : Fin (k + 1) → (Fin k → ℝ)) (V : Matrix (Fin k) (Fin k) ℝ)
    (hx : ∀ m : Fin k, x m.succ = x 0 + fun j => V j m) (hV : V.det ≠ 0)
    (ρ : Fin (k + 1) → ℝ) (hsum : ∑ i, ρ i = 0) (hrel : ∑ i, ρ i • x i = 0) : ρ = 0 := by
  have key : ∀ j, ∑ m : Fin k, V j m * ρ m.succ = 0 := by
    intro j
    have h := congrFun hrel j
    rw [Finset.sum_apply, Fin.sum_univ_succ] at h
    have hx' : ∀ m : Fin k, x m.succ j = x 0 j + V j m := fun m => by rw [hx m]; rfl
    simp only [Pi.smul_apply, smul_eq_mul, hx'] at h
    have hs := hsum
    rw [Fin.sum_univ_succ] at hs
    have h2 : ∑ m : Fin k, ρ m.succ * (x 0 j + V j m)
        = (∑ m : Fin k, ρ m.succ) * x 0 j + ∑ m : Fin k, V j m * ρ m.succ := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m _ => by ring
    rw [h2, show ∑ m : Fin k, ρ m.succ = -ρ 0 by linarith, Pi.zero_apply] at h
    linarith
  have hmul : Matrix.mulVec V (ρ ∘ Fin.succ) = 0 := by
    funext j; simp only [Matrix.mulVec, dotProduct, Function.comp_apply, Pi.zero_apply]
    exact key j
  have h0 := Matrix.eq_zero_of_mulVec_eq_zero hV hmul
  funext i
  induction i using Fin.cases with
  | zero =>
    rw [Fin.sum_univ_succ] at hsum
    have : ∑ m : Fin k, ρ m.succ = 0 :=
      Finset.sum_eq_zero fun m _ => congrFun h0 m
    simp only [Pi.zero_apply]; linarith
  | succ m => exact congrFun h0 m

/-- **A chain with `det C ≠ 0` is affinely independent.** -/
theorem chain_indep (x : Fin (k + 1) → (Fin k → ℝ)) (C : Matrix (Fin k) (Fin k) ℝ)
    (hC : ∀ m : Fin k, ∀ j, x m.succ j - x m.castSucc j = C j m) (hdet : C.det ≠ 0)
    (ρ : Fin (k + 1) → ℝ) (hsum : ∑ i, ρ i = 0) (hrel : ∑ i, ρ i • x i = 0) : ρ = 0 :=
  simplex_indep x (C * upperOnes k) (chain_col x C hC)
    (by rw [Matrix.det_mul, det_upperOnes, mul_one]; exact hdet) ρ hsum hrel

/-- If the points other than `q_{v₀}` are affinely independent and `λ_{v₀} ≠ 0`, every affine
relation is a multiple of `λ`. -/
theorem uniq_of_indep (q : Fin (k + 2) → (Fin k → ℝ)) (lam : Fin (k + 2) → ℝ)
    (hsum : ∑ i, lam i = 0) (hrel : ∑ i, lam i • q i = 0) (v0 : Fin (k + 2)) (hv0 : lam v0 ≠ 0)
    (hind : ∀ ρ : Fin (k + 1) → ℝ, ∑ i, ρ i = 0 → ∑ i, ρ i • q (v0.succAbove i) = 0 → ρ = 0) :
    ∀ ρ : Fin (k + 2) → ℝ, ∑ i, ρ i = 0 → ∑ i, ρ i • q i = 0 → ∃ c : ℝ, ρ = c • lam := by
  intro ρ hρs hρr
  set c := ρ v0 / lam v0
  set ρ' := ρ - c • lam
  have hs' : ∑ i, ρ' i = 0 := by
    simp only [ρ', Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hρs, hsum, mul_zero, sub_zero]
  have hr' : ∑ i, ρ' i • q i = 0 := by
    simp only [ρ', Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_smul, mul_smul,
      Finset.sum_sub_distrib, ← Finset.smul_sum, hρr, hrel, smul_zero, sub_zero]
  have hv : ρ' v0 = 0 := by
    simp only [ρ', Pi.sub_apply, Pi.smul_apply, smul_eq_mul, c]; field_simp; ring
  have h := hind (ρ' ∘ v0.succAbove) (by
      rw [Fin.sum_univ_succAbove _ v0, hv, zero_add] at hs'; exact hs') (by
      rw [Fin.sum_univ_succAbove (fun i => ρ' i • q i) v0, hv, zero_smul, zero_add] at hr'
      exact hr')
  refine ⟨c, funext fun i => ?_⟩
  have : ρ' i = 0 := by
    by_cases hi : i = v0
    · rw [hi, hv]
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
      exact congrFun h j
  simp only [ρ', Pi.sub_apply, sub_eq_zero] at this
  exact this

end DiscreteGeometry.Dim
