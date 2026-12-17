import DiscreteGeometry.DimCircuit

/-! A triangulation for the cycle obstruction to perfect polycubes.
A support S chooses the column e_(σ i) - e_i at i ∈ S, and e_i elsewhere.
Cancel opposing coefficients at a vertex by taking the least feasible flow. -/
open MeasureTheory Set
open DiscreteGeometry.Dim
namespace DiscreteGeometry.Cycle
noncomputable section

variable {m : ℕ}
abbrev Pt (m : ℕ) := Fin m → ℝ
abbrev Perm (m : ℕ) := Equiv.Perm (Fin m)
def e (i : Fin m) : Pt m := Pi.single i 1
def vertices (σ : Perm m) : Set (Pt m) :=
  insert 0 (range (e (m := m)) ∪ range (fun i => e (σ i) - e i))

def mat (σ : Perm m) (S : Finset (Fin m)) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun j i => if i ∈ S then (e (σ i) - e i) j else e i j

def feasible (σ : Perm m) (x b : Pt m) : Prop :=
  (∀ i, 0 ≤ b i) ∧ (∀ i, b (σ.symm i) ≤ x i + b i)

def region (σ : Perm m) : Set (Pt m) :=
  {x | ∃ b, feasible σ x b ∧ ∑ i, (x i + b i) ≤ 1}

lemma convex_region (σ : Perm m) : Convex ℝ (region σ) := by
  rintro x ⟨b,⟨hb,hx⟩,hs⟩ y ⟨c,⟨hc,hy⟩,ht⟩ u v hu hv huv
  refine ⟨u • b + v • c, ⟨fun i => ?_, fun i => ?_⟩, ?_⟩
  · exact add_nonneg (mul_nonneg hu (hb i)) (mul_nonneg hv (hc i))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left (hx i) hu, mul_le_mul_of_nonneg_left (hy i) hv]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum] at hs ht ⊢
    nlinarith [mul_le_mul_of_nonneg_left hs hu, mul_le_mul_of_nonneg_left ht hv]

lemma in_region (σ : Perm m) : convexHull ℝ (vertices σ) ⊆ region σ := by
  refine convexHull_min ?_ (convex_region σ)
  rintro x (rfl | ⟨i,rfl⟩ | ⟨i,rfl⟩)
  · exact ⟨0, by simp [feasible], by simp⟩
  · refine ⟨0, ⟨by simp, fun j => ?_⟩, ?_⟩
    · simp [e, Pi.single_apply]; split <;> norm_num
    · simp [e, Pi.single_apply]
  · refine ⟨e i, ⟨fun j => ?_, fun j => ?_⟩, ?_⟩
    · simp [e, Pi.single_apply]; split <;> norm_num
    · simp [e, Pi.single_apply, Equiv.symm_apply_eq]
    · simp [e, Pi.single_apply]

lemma least_flow (σ : Perm m) (x b : Pt m) (hb : feasible σ x b) :
    ∃ c, feasible σ x c ∧ ∀ d, feasible σ x d → ∀ i, c i ≤ d i := by
  let F := {d : Pt m // feasible σ x d}
  let : Nonempty F := ⟨⟨b,hb⟩⟩
  let c : Pt m := fun i => ⨅ d : F, d.val i
  have low (d : Pt m) (hd : feasible σ x d) (i : Fin m) : c i ≤ d i :=
    ciInf_le (f := fun z : F => z.val i) ⟨0, by
      rintro _ ⟨z,rfl⟩; exact z.property.1 i⟩ ⟨d,hd⟩
  refine ⟨c, ⟨fun i => le_ciInf fun d => d.property.1 i, fun i => ?_⟩, low⟩
  rw [← sub_le_iff_le_add']
  refine le_ciInf fun d => ?_
  exact sub_le_iff_le_add'.mpr ((low d.val d.property _).trans (d.property.2 i))

lemma normalized (σ : Perm m) (x : Pt m) (hx : x ∈ region σ) [Nonempty (Fin m)] :
    ∃ c, feasible σ x c ∧ (∑ i, (x i + c i)) ≤ 1 ∧
      (∃ i, c i = 0) ∧ ∀ i, 0 < c i → x i + c i = c (σ.symm i) := by
  obtain ⟨b,hb,hs⟩ := hx
  obtain ⟨c,hc,low⟩ := least_flow σ x b hb
  refine ⟨c,hc, le_trans (Finset.sum_le_sum fun i _ =>
    add_le_add_right (low b hb i) _) hs, ?_, ?_⟩
  · obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ c Finset.univ_nonempty
    have h : feasible σ x (fun i => c i - c j) := by
      refine ⟨fun i => sub_nonneg.mpr (hj i (Finset.mem_univ i)), fun i => ?_⟩
      dsimp
      linarith [hc.2 i]
    have := low _ h j
    exact ⟨j, by linarith [hc.1 j]⟩
  · let d : Pt m := fun i => max 0 (c (σ.symm i) - x i)
    have hd (i : Fin m) : d i ≤ c i := max_le (hc.1 i) (by linarith [hc.2 i])
    have hf : feasible σ x d := by
      refine ⟨fun _ => le_max_left _ _, fun i => (hd _).trans ?_⟩
      exact sub_le_iff_le_add'.mp (le_max_right _ _)
    intro i hi
    have he := low d hf i
    unfold d at he
    rw [le_max_iff] at he
    linarith [he.resolve_left (not_le.mpr hi), hc.2 i]

def piece (σ : Perm m) (S : Finset (Fin m)) : Set (Pt m) :=
  convexHull ℝ (simplexV 0 (mat σ S))

lemma covered (σ : Perm m) (x : Pt m) (hx : x ∈ region σ) [Nonempty (Fin m)] :
    ∃ S : Finset (Fin m), S ≠ Finset.univ ∧ x ∈ piece σ S := by
  obtain ⟨c,hc,hs,⟨i₀,h₀⟩,he⟩ := normalized σ x hx
  let S := Finset.univ.filter (fun i => 0 < c i)
  have hS (i : Fin m) : i ∈ S ↔ 0 < c i := by simp [S]
  refine ⟨S, fun h => ?_, ?_⟩
  · have := (hS i₀).mp (by rw [h]; simp)
    linarith
  let w (i : Fin m) := x i + c i + c i - c (σ.symm i)
  have hw (i : Fin m) : 0 ≤ w i := by unfold w; linarith [hc.1 i,hc.2 i]
  have hs' : ∑ i, w i ≤ 1 := by
    simp only [w, Finset.sum_sub_distrib, Finset.sum_add_distrib, Equiv.sum_comp] at hs ⊢
    linarith
  let v (i : Fin m) : Pt m := fun j => mat σ S j i
  have hterm (i j : Fin m) :
      w i * v i j = (x i - c (σ.symm i)) * e i j + c i * e (σ i) j := by
    simp only [v,mat,Matrix.of_apply,w]
    split_ifs with hi
    · rw [he i ((hS i).mp hi), Pi.sub_apply]
      have hh := he i ((hS i).mp hi)
      rw [← hh]
      ring
    · have hzero : c i = 0 := le_antisymm (not_lt.mp (mt (hS i).mpr hi)) (hc.1 i)
      rw [hzero]
      ring
  have hsum : ∑ i, w i • v i = x := by
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hterm, Finset.sum_add_distrib]
    simp [e, Pi.single_apply, ← Equiv.symm_apply_eq]
  let q : Option (Fin m) → Pt m := fun z => z.elim 0 v
  have hr : simplexV 0 (mat σ S) = range q := by
    ext y
    simp [simplexV, q, v, Option.exists, eq_comm]
  rw [piece, hr, mem_hull_range]
  refine ⟨fun z => z.elim (1-∑ i, w i) w, ?_, ?_, ?_⟩
  · rintro (_ | i)
    · exact sub_nonneg.mpr hs'
    · exact hw i
  · simp [Fintype.sum_option]
  · simpa [Fintype.sum_option,q] using hsum

lemma subset_vertices (σ : Perm m) (S : Finset (Fin m)) :
    simplexV 0 (mat σ S) ⊆ vertices σ := by
  rintro x (rfl | ⟨i,rfl⟩)
  · exact Set.mem_insert _ _
  simp only [zero_add, mat, Matrix.of_apply]
  by_cases h : i ∈ S
  · simp only [h, ite_true]
    exact Or.inr (Or.inr ⟨i,rfl⟩)
  · simp only [h, ite_false]
    exact Or.inr (Or.inl ⟨i,rfl⟩)

lemma unimodular (σ : Perm m) (hσ : σ.IsCycle) (hn : ∀ i, σ i ≠ i)
    (S : Finset (Fin m)) (hS : S ≠ Finset.univ) : |(mat σ S).det| = 1 := by
  rw [Matrix.det_apply', Finset.sum_eq_single (1 : Perm m)]
  · simp only [map_one, Units.val_one, Int.cast_one, one_mul, Equiv.Perm.one_apply,
      Finset.abs_prod]
    refine Finset.prod_eq_one fun i _ => ?_
    by_cases h : i ∈ S <;> simp [mat,e,Pi.single_apply,h,Ne.symm (hn i)]
  · intro τ _ hτ
    suffices ∃ i, mat σ S (τ i) i = 0 by
      obtain ⟨i,hi⟩ := this
      exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) hi)
    by_contra! h
    have step (i : Fin m) (hi : τ i ≠ i) : i ∈ S ∧ τ i = σ i := by
      have ne := h i
      by_cases hs : i ∈ S
      · refine ⟨hs, ?_⟩
        by_contra he
        simp [mat,e,Pi.single_apply,hs,hi,he] at ne
      · simp [mat,e,Pi.single_apply,hs,hi] at ne
    obtain ⟨i,hi⟩ : ∃ i, τ i ≠ i := by
      by_contra! hh
      exact hτ (Equiv.ext hh)
    apply hS
    ext j
    obtain ⟨n,rfl⟩ := hσ.exists_pow_eq (hn i) (hn j)
    have move (n : ℕ) : τ ((σ^n) i) ≠ (σ^n) i := by
      induction n with
      | zero => simpa using hi
      | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        intro eq
        exact hn _ (τ.injective (eq.trans (step _ ih).2.symm))
    exact iff_of_true (step _ (move n)).1 (Finset.mem_univ _)
  · simp


lemma separate (σ : Perm m) (S T : Finset (Fin m)) (j : Fin m)
    (hj : j ∈ S) (hj' : j ∉ T) : AEDisjoint volume (piece σ S) (piece σ T) := by
  classical
  let A (i : Fin m) := ∀ P : Fin m → Prop, P j →
    (∀ k, k ∈ S → P (σ k) → P k) → P i
  have aj : A j := fun _ h _ => h
  have back (i : Fin m) (h : i ∈ S) (ha : A (σ i)) : A i :=
    fun P h₁ h₂ => h₂ i h (ha P h₁ h₂)
  have inv (i : Fin m) (ha : A i) : i = j ∨ i ∈ S ∧ A (σ i) := by
    apply ha (fun u => u = j ∨ u ∈ S ∧ A (σ u)) (Or.inl rfl)
    intro k hk hk'
    refine Or.inr ⟨hk, ?_⟩
    rcases hk' with h | ⟨h,h'⟩
    · rw [h]; exact aj
    · exact back _ h h'
  let w : Pt m := fun i => if A i then 1 else 0
  have ne : w ≠ 0 := by
    intro h
    have := congrFun h j
    simp [w,aj] at this
  have one (i : Fin m) : ∑ l, w l * e i l = w i := by simp [e, Pi.single_apply]
  have eval (U : Finset (Fin m)) (i : Fin m) :
      ∑ l, w l * (mat σ U l i) = if i ∈ U then w (σ i) - w i else w i := by
    by_cases h : i ∈ U <;> simp [mat,h,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib,one]
  unfold piece
  refine aedisjoint_of_sep ne (c := 0) (hull_le_of_le ?_) (hull_ge_of_ge ?_)
  · rw [forall_mem_simplexV]
    refine ⟨by simp, fun i => ?_⟩
    simp only [zero_add,eval]
    by_cases h : i ∈ S
    · simp only [h, ite_true]
      simp only [w]
      split_ifs with h₁ h₂ <;> norm_num
      exact h₂ (back i h h₁)
    · have hi : ¬ A i := by
        intro ha
        rcases inv i ha with rfl | hh
        · contradiction
        · exact h hh.1
      simp [h,w,hi]
  · rw [forall_mem_simplexV]
    refine ⟨by simp, fun i => ?_⟩
    simp only [zero_add,eval]
    by_cases h : i ∈ T
    · simp only [h, ite_true]
      by_cases hi : A i
      · have hs := ((inv i hi).resolve_left (fun he => hj' (he ▸ h))).2
        simp [w,hi,hs]
      · simp [w,hi]; split <;> norm_num
    · simp [h,w]; split <;> norm_num

abbrev Proper (m : ℕ) := {S : Finset (Fin m) // S ≠ Finset.univ}

lemma pieces (σ : Perm m) [Nonempty (Fin m)] :
    convexHull ℝ (vertices σ) = ⋃ S : Proper m, piece σ S.val := by
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨S,hS,hs⟩ := covered σ x (in_region σ hx)
    exact mem_iUnion.mpr ⟨⟨S,hS⟩,hs⟩
  · exact iUnion_subset fun S => convexHull_mono (subset_vertices σ S.val)

theorem cycle_volume (σ : Perm m) [Nonempty (Fin m)]
    (hσ : σ.IsCycle) (hn : ∀ i, σ i ≠ i) :
    volume (convexHull ℝ (vertices σ)) =
      ENNReal.ofReal (((2^m-1 : ℕ) : ℝ) / m.factorial) := by
  classical
  have dis : Pairwise (Function.onFun (AEDisjoint volume)
      (fun S : Proper m => piece σ S.val)) := by
    intro S T hne
    by_cases h : ∃ i, i ∈ S.val ∧ i ∉ T.val
    · obtain ⟨i,hi,hi'⟩ := h
      exact separate σ _ _ i hi hi'
    · push Not at h
      obtain ⟨i,hi,hi'⟩ : ∃ i, i ∈ T.val ∧ i ∉ S.val := by
        by_contra! h'
        exact hne (Subtype.ext (Finset.ext fun i => ⟨h i,h' i⟩))
      exact (separate σ _ _ i hi hi').symm
  have hm (S : Proper m) : MeasurableSet (piece σ S.val) :=
    (((finite_range _).insert (0 : Pt m)).isCompact_convexHull ℝ).isClosed.measurableSet
  have card : Fintype.card (Proper m) = 2^m - 1 := by
    rw [Fintype.card_subtype_compl (fun s : Finset (Fin m) => s = Finset.univ)]
    simp
  rw [pieces, measure_iUnion₀ dis (fun i => (hm i).nullMeasurableSet), tsum_fintype]
  simp only [piece,volume_simplex, fun S : Proper m => unimodular σ hσ hn S.val S.property]
  rw [Finset.sum_const,Finset.card_univ,card,nsmul_eq_mul,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- A nonnegative deficit, concave in a single edge length, cannot
decrease when that length increases. -/
theorem slack_mono (f : ℝ → ℝ) (hf : ConcaveOn ℝ (Ici 0) f)
    (hn : ∀ s, 0 ≤ s → 0 ≤ f s) : MonotoneOn f (Ici 0) := by
  intro s hs t ht hst
  change 0 ≤ s at hs
  change 0 ≤ t at ht
  by_contra! bad
  let b := (f s - f t) / (1 + f s)
  have hfs := hn s hs
  have hft := hn t ht
  have pos : 0 < 1 + f s := by linarith
  have hb : 0 < b := div_pos (by linarith) pos
  have hb' : b ≤ 1 := (div_le_iff₀ pos).mpr (by linarith)
  let r := s + (t-s)/b
  have hr : 0 ≤ r := add_nonneg hs (div_nonneg (sub_nonneg.mpr hst) hb.le)
  have h := hf.2 (show s ∈ Ici (0:ℝ) from hs) (show r ∈ Ici (0:ℝ) from hr)
    (sub_nonneg.mpr hb') hb.le (by ring)
  simp only [smul_eq_mul] at h
  have eq : (1-b)*s+b*r = t := by unfold r; field_simp; ring
  rw [eq] at h
  have eb : b*(1+f s) = f s-f t := div_mul_cancel₀ _ pos.ne'
  nlinarith [mul_nonneg hb.le (hn r hr)]

end
end DiscreteGeometry.Cycle
