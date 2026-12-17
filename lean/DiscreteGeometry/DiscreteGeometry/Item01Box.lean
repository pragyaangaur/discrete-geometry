import DiscreteGeometry.DimHullLower

/-!
# Item 1: the box with two opposite corners cut off, upper bound

Let `A, B, C ≥ 1`. A set `X ⊆ ℝ³` whose points lie in the box `[0, A] × [0, B] × [0, C]` and
satisfy `1 ≤ x + y + z ≤ A + B + C - 1` has a hull of volume at most `ABC - 1/3`: the two corner
simplices at `(0, 0, 0)` and `(A, B, C)`, each of volume `1/6`, lie in the box and meet the hull
only in planes.

This is the upper half of the exact volume `6 vol Q = 6ABC - 2` of the hull of an `a × b × c`
box of lattice points with two opposite corners removed (see the argument for item 01).
-/

open MeasureTheory Set

namespace DiscreteGeometry.Dim

/-- The sum of the coordinates as a linear form. -/
lemma sum3 (x : Fin 3 → ℝ) : ∑ j, (1 : Fin 3 → ℝ) j * x j = x 0 + x 1 + x 2 := by
  simp [Fin.sum_univ_three]

lemma coord3 (i : Fin 3) (x : Fin 3 → ℝ) : ∑ j, (Pi.single i 1 : Fin 3 → ℝ) j * x j = x i := by
  simp [Pi.single_apply]

/-- **Upper bound for the truncated box.** -/
theorem truncBox_le (A B C : ℝ) (hA : 1 ≤ A) (hB : 1 ≤ B) (hC : 1 ≤ C) (X : Set (Fin 3 → ℝ))
    (hX : ∀ x ∈ X, 0 ≤ x 0 ∧ x 0 ≤ A ∧ 0 ≤ x 1 ∧ x 1 ≤ B ∧ 0 ≤ x 2 ∧ x 2 ≤ C ∧
      1 ≤ x 0 + x 1 + x 2 ∧ x 0 + x 1 + x 2 ≤ A + B + C - 1) :
    volume (convexHull ℝ X) + ENNReal.ofReal (1 / 6) + ENNReal.ofReal (1 / 6)
      ≤ ENNReal.ofReal (A * B * C) := by
  set F : Fin 3 → ℝ := ![A, B, C] with hF
  set T := convexHull ℝ (simplexV 0 (1 : Matrix (Fin 3) (Fin 3) ℝ)) with hT
  set T' := convexHull ℝ (simplexV F (-1 : Matrix (Fin 3) (Fin 3) ℝ)) with hT'
  set K := convexHull ℝ X with hK
  set box := Icc (0 : Fin 3 → ℝ) F with hbox
  -- bounds on the three sets through linear forms
  have Kb : ∀ i : Fin 3, ∀ x ∈ K, 0 ≤ x i ∧ x i ≤ F i := by
    intro i x hx
    refine ⟨?_, ?_⟩
    · have := hull_ge_of_ge (w := Pi.single i 1) (c := 0) (A := X) (fun y hy => by
        rw [coord3]; obtain ⟨h0, h1, h2, h3, h4, h5, -⟩ := hX y hy
        fin_cases i <;> simpa) x hx
      rwa [coord3] at this
    · have := hull_le_of_le (w := Pi.single i 1) (c := F i) (A := X) (fun y hy => by
        rw [coord3]; obtain ⟨h0, h1, h2, h3, h4, h5, -⟩ := hX y hy
        fin_cases i <;> simpa [hF]) x hx
      rwa [coord3] at this
  have Ks : ∀ x ∈ K, 1 ≤ x 0 + x 1 + x 2 ∧ x 0 + x 1 + x 2 ≤ A + B + C - 1 := by
    intro x hx
    refine ⟨?_, ?_⟩
    · have := hull_ge_of_ge (w := 1) (c := 1) (A := X) (fun y hy => by
        rw [sum3]; exact (hX y hy).2.2.2.2.2.2.1) x hx
      rwa [sum3] at this
    · have := hull_le_of_le (w := 1) (c := A + B + C - 1) (A := X) (fun y hy => by
        rw [sum3]; exact (hX y hy).2.2.2.2.2.2.2) x hx
      rwa [sum3] at this
  have Tb : ∀ i : Fin 3, ∀ x ∈ T, 0 ≤ x i ∧ x i ≤ F i := by
    intro i x hx
    refine ⟨?_, ?_⟩
    · have := hull_ge_of_ge (w := Pi.single i 1) (c := 0) (A := simplexV 0 1)
        (forall_mem_simplexV.mpr ⟨by simp, fun m => by
          rw [coord3]; simp [Matrix.one_apply]; split_ifs <;> norm_num⟩) x hx
      rwa [coord3] at this
    · have := hull_le_of_le (w := Pi.single i 1) (c := F i) (A := simplexV 0 1)
        (forall_mem_simplexV.mpr ⟨by fin_cases i <;> simp [hF] <;> linarith, fun m => by
          rw [coord3]; simp [Matrix.one_apply]
          split_ifs <;> fin_cases i <;> simp [hF] <;> linarith⟩) x hx
      rwa [coord3] at this
  have Ts : ∀ x ∈ T, x 0 + x 1 + x 2 ≤ 1 := by
    intro x hx
    have := hull_le_of_le (w := 1) (c := 1) (A := simplexV 0 1)
      (forall_mem_simplexV.mpr ⟨by simp, fun m => by
        rw [sum3]; fin_cases m <;> simp [Matrix.one_apply]⟩) x hx
    rwa [sum3] at this
  have T'b : ∀ i : Fin 3, ∀ x ∈ T', 0 ≤ x i ∧ x i ≤ F i := by
    intro i x hx
    refine ⟨?_, ?_⟩
    · have := hull_ge_of_ge (w := Pi.single i 1) (c := 0) (A := simplexV F (-1))
        (forall_mem_simplexV.mpr ⟨by rw [coord3]; fin_cases i <;> simp [hF] <;> linarith,
          fun m => by
          rw [coord3]; simp [Matrix.one_apply]
          split_ifs <;> fin_cases i <;> simp [hF] <;> linarith⟩) x hx
      rwa [coord3] at this
    · have := hull_le_of_le (w := Pi.single i 1) (c := F i) (A := simplexV F (-1))
        (forall_mem_simplexV.mpr ⟨by rw [coord3], fun m => by
          rw [coord3]; simp [Matrix.one_apply] <;> split_ifs <;> simp⟩) x hx
      rwa [coord3] at this
  have T's : ∀ x ∈ T', A + B + C - 1 ≤ x 0 + x 1 + x 2 := by
    intro x hx
    have := hull_ge_of_ge (w := 1) (c := A + B + C - 1) (A := simplexV F (-1))
      (forall_mem_simplexV.mpr ⟨by rw [sum3]; simp [hF], fun m => by
        rw [sum3]; fin_cases m <;> simp [Matrix.one_apply, hF] <;> linarith⟩) x hx
    rwa [sum3] at this
  have inBox : ∀ S : Set (Fin 3 → ℝ), (∀ i : Fin 3, ∀ x ∈ S, 0 ≤ x i ∧ x i ≤ F i) → S ⊆ box :=
    fun S h x hx => ⟨fun i => (h i x hx).1, fun i => (h i x hx).2⟩
  have hw : (1 : Fin 3 → ℝ) ≠ 0 := fun h => by simpa using congrFun h 0
  have hP1 : volume {x : Fin 3 → ℝ | ∑ j, (1 : Fin 3 → ℝ) j * x j = 1} = 0 :=
    volume_hyperplane hw 1
  have hP2 : volume {x : Fin 3 → ℝ | ∑ j, (1 : Fin 3 → ℝ) j * x j = A + B + C - 1} = 0 :=
    volume_hyperplane hw _
  have hKT : volume (K ∩ T) = 0 := measure_mono_null (fun x hx => by
    simp only [mem_ofPred_eq, sum3]; linarith [(Ks x hx.1).1, Ts x hx.2]) hP1
  have hKT' : volume ((K ∪ T) ∩ T') = 0 := by
    refine measure_mono_null (fun x hx => ?_) hP2
    simp only [mem_ofPred_eq, sum3]
    rcases hx.1 with h | h
    · linarith [(Ks x h).2, T's x hx.2]
    · linarith [Ts x h, T's x hx.2]
  have mT : MeasurableSet T := (((finite_range _).insert _).isCompact_convexHull (𝕜 := ℝ)).isClosed.measurableSet
  have mT' : MeasurableSet T' :=
    (((finite_range _).insert _).isCompact_convexHull (𝕜 := ℝ)).isClosed.measurableSet
  have h1 := measure_union_add_inter₀ (μ := volume) K mT.nullMeasurableSet
  have h2 := measure_union_add_inter₀ (μ := volume) (K ∪ T) mT'.nullMeasurableSet
  rw [hKT, add_zero] at h1
  rw [hKT', add_zero, h1] at h2
  have vT : volume T = ENNReal.ofReal (1 / 6) := by
    rw [hT, volume_simplex]; simp [Nat.factorial]
  have vT' : volume T' = ENNReal.ofReal (1 / 6) := by
    rw [hT', volume_simplex, Matrix.det_neg, Matrix.det_one]; norm_num [Nat.factorial]
  have vbox : volume box = ENNReal.ofReal (A * B * C) := by
    rw [hbox, Real.volume_Icc_pi, Fin.prod_univ_three]
    simp only [hF, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Pi.zero_apply, sub_zero]
    rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by positivity)]
    rfl
  have key : volume K + volume T + volume T' ≤ ENNReal.ofReal (A * B * C) := by
    rw [← h2, ← vbox]
    exact measure_mono (union_subset (union_subset (inBox K Kb) (inBox T Tb)) (inBox T' T'b))
  rwa [vT, vT'] at key

end DiscreteGeometry.Dim
