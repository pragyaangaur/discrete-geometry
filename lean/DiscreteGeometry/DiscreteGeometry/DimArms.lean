import DiscreteGeometry.DimPolycube
import DiscreteGeometry.DimSimplex

/-!
# The maximum hull volume of a polycube in every dimension

**Theorem (`polycube_max`).** For `d ≥ 1` and `n ≥ 1`, the largest hull volume of a
`d`-dimensional polycube with `n` cells is

  `F(b) = ∑_{I ⊆ {1, …, d}} (1 / |I|!) ∏_{i ∈ I} ⌊(n − 2 + i) / d⌋`,

which is Theorem 1 of Part I (the bound conjectured by Bezdek, Braß and Harborth).

The upper bound is `polycube_bound`. It is attained by `d` orthogonal arms of lengths
`a₁, …, a_d` attached to one cell (`arms a`): every projection `π_J` of its lower corners has the
coordinate simplex with vertices `0` and `a_j e_j` as hull, so Lemma B gives exactly `F(a)`.
-/

open MeasureTheory Set

namespace DiscreteGeometry.Dim

attribute [local instance] Classical.propDecidable

variable {d : ℕ}

/-- The arm of length `a` along `eⱼ`, without the base cell. -/
def arm (j : Fin d) (a : ℕ) : Finset (Fin d → ℤ) :=
  (Finset.Icc 1 a).image fun t : ℕ => (t : ℤ) • Pi.single j 1

/-- `d` orthogonal arms of lengths `a j` attached to the cell `0`. -/
def arms (a : Fin d → ℕ) : Finset (Fin d → ℤ) :=
  insert 0 (Finset.univ.biUnion fun j => arm j (a j))

lemma mem_arms {a : Fin d → ℕ} {c : Fin d → ℤ} :
    c ∈ arms a ↔ c = 0 ∨ ∃ j, ∃ t : ℕ, 1 ≤ t ∧ t ≤ a j ∧ c = (t : ℤ) • Pi.single j 1 := by
  simp only [arms, arm, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro (h | ⟨j, t, ⟨h1, h2⟩, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨j, t, h1, h2, rfl⟩
  · rintro (h | ⟨j, t, h1, h2, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨j, t, ⟨h1, h2⟩, rfl⟩

lemma smul_single_apply (t : ℤ) (j k : Fin d) :
    (t • Pi.single j (1 : ℤ) : Fin d → ℤ) k = if k = j then t else 0 := by
  by_cases h : k = j
  · subst h; simp
  · simp [h]

lemma card_arms (a : Fin d → ℕ) : (arms a).card = ∑ j, a j + 1 := by
  rw [arms, Finset.card_insert_of_notMem, Finset.card_biUnion]
  · congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [arm, Finset.card_image_of_injective, Nat.card_Icc, Nat.add_sub_cancel]
    intro t t' h
    have := congrFun h j
    simpa using this
  · intro j _ k _ hjk
    rw [Function.onFun, Finset.disjoint_left]
    intro c hc hc'
    simp only [arm, Finset.mem_image, Finset.mem_Icc] at hc hc'
    obtain ⟨t, ⟨ht, -⟩, rfl⟩ := hc
    obtain ⟨t', -, h⟩ := hc'
    have := congrFun h j
    simp [smul_single_apply, hjk] at this
    omega
  · intro h
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, arm, Finset.mem_image,
      Finset.mem_Icc] at h
    obtain ⟨j, t, ⟨ht, -⟩, h⟩ := h
    have := congrFun h j
    rw [smul_single_apply, if_pos rfl] at this
    simp at this; omega

/-- The arms form a polycube. -/
lemma isPolycube_arms (a : Fin d → ℕ) : IsPolycube (arms a) := by
  have h0 : (0 : Fin d → ℤ) ∈ arms a := Finset.mem_insert_self _ _
  have hmem : ∀ j (t : ℕ), t ≤ a j → (t : ℤ) • Pi.single j (1 : ℤ) ∈ arms a := by
    intro j t ht
    rcases Nat.eq_zero_or_pos t with rfl | ht0
    · simpa using h0
    · exact mem_arms.mpr (Or.inr ⟨j, t, ht0, ht, rfl⟩)
  have hreach : ∀ j (t : ℕ) (ht : t ≤ a j),
      ((cellGraph d).induce (arms a : Set (Fin d → ℤ))).Reachable ⟨0, h0⟩
        ⟨(t : ℤ) • Pi.single j 1, hmem j t ht⟩ := by
    intro j t
    induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro ht
      refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ?_)
      show (cellGraph d).Adj _ _
      refine ⟨?_, Or.inl ⟨j, ?_⟩⟩
      · intro h; have := congrFun h j; simp at this
      · show (((t + 1 : ℕ) : ℤ) • Pi.single j (1 : ℤ) : Fin d → ℤ)
          = (t : ℤ) • Pi.single j (1 : ℤ) + Pi.single j (1 : ℤ)
        push_cast; rw [add_smul, one_smul]
  have key : ∀ w : (arms a : Set (Fin d → ℤ)),
      ((cellGraph d).induce (arms a : Set (Fin d → ℤ))).Reachable ⟨0, h0⟩ w := by
    rintro ⟨w, hw⟩
    rcases mem_arms.mp hw with rfl | ⟨j, t, -, ht, rfl⟩
    · rfl
    · exact hreach j t ht
  have : Nonempty (arms a : Set (Fin d → ℤ)) := ⟨⟨0, h0⟩⟩
  exact ⟨fun u v => (key u).symm.trans (key v)⟩

lemma toRd_smul_single (t : ℕ) (j : Fin d) :
    Cubes.toRd ((t : ℤ) • Pi.single j (1 : ℤ)) = Pi.single j (t : ℝ) := by
  funext k
  by_cases h : k = j
  · subst h; simp [Cubes.toRd]
  · simp [Cubes.toRd, h]

/-- The hull of a projection of the arms is a coordinate simplex. -/
lemma hull_sel_arms {k : ℕ} (σ : Fin k → Fin d) (hσ : Function.Injective σ) (a : Fin d → ℕ) :
    convexHull ℝ (sel σ '' (Cubes.toRd '' (arms a : Set (Fin d → ℤ))))
      = convexHull ℝ (insert 0 (range fun m => Pi.single m ((a (σ m) : ℕ) : ℝ))) := by
  set V := insert (0 : Fin k → ℝ) (range fun m => Pi.single m ((a (σ m) : ℕ) : ℝ))
  have hsel : ∀ (t : ℕ) (j : Fin d), sel σ (Pi.single j (t : ℝ))
      = if h : ∃ m, σ m = j then Pi.single (Classical.choose h) (t : ℝ) else 0 := by
    intro t j
    funext m'
    split_ifs with h
    · have hm := Classical.choose_spec h
      by_cases hm' : m' = Classical.choose h
      · rw [hm']; simp [sel, hm]
      · have : σ m' ≠ j := fun e => hm' (hσ (e.trans hm.symm))
        simp [sel, this, hm']
    · push Not at h; simp [sel, h m']
  apply Subset.antisymm
  · refine convexHull_min ?_ (convex_convexHull ℝ V)
    rintro _ ⟨_, ⟨c, hc, rfl⟩, rfl⟩
    rcases mem_arms.mp hc with rfl | ⟨j, t, ht1, ht, rfl⟩
    · exact subset_convexHull ℝ V (Or.inl (by funext m; simp [sel, Cubes.toRd]))
    rw [toRd_smul_single, hsel]
    split_ifs with h
    · set m := Classical.choose h
      have hm : σ m = j := Classical.choose_spec h
      have hv : Pi.single m ((a (σ m) : ℕ) : ℝ) ∈ convexHull ℝ V :=
        subset_convexHull ℝ V (mem_insert_of_mem _ ⟨m, rfl⟩)
      have h0 : (0 : Fin k → ℝ) ∈ convexHull ℝ V := subset_convexHull ℝ V (mem_insert _ _)
      have hpos : (0 : ℝ) < a j := by exact_mod_cast (show 0 < a j by omega)
      refine (convex_convexHull ℝ V).segment_subset h0 hv
        ⟨1 - t / a j, t / a j, ?_, by positivity, by ring, ?_⟩
      · rw [sub_nonneg, div_le_one hpos]; exact_mod_cast ht
      · rw [smul_zero, zero_add, hm]
        funext m'
        by_cases hm' : m' = m
        · subst hm'; simp; field_simp
        · simp [hm']
    · exact subset_convexHull ℝ V (mem_insert _ _)
  · apply convexHull_mono
    rintro _ (rfl | ⟨m, rfl⟩)
    · refine ⟨Cubes.toRd 0, ⟨0, Finset.mem_insert_self _ _, rfl⟩, ?_⟩
      funext m; simp [sel, Cubes.toRd]
    · refine ⟨Cubes.toRd (((a (σ m) : ℕ) : ℤ) • Pi.single (σ m) 1), ⟨_, ?_, rfl⟩, ?_⟩
      · rcases Nat.eq_zero_or_pos (a (σ m)) with h | h
        · rw [h, Nat.cast_zero, zero_smul]; exact Finset.mem_insert_self _ _
        · exact mem_arms.mpr (Or.inr ⟨σ m, a (σ m), h, le_rfl, rfl⟩)
      · rw [toRd_smul_single, hsel, dif_pos ⟨m, rfl⟩]
        have : Classical.choose (⟨m, rfl⟩ : ∃ m', σ m' = σ m) = m :=
          hσ (Classical.choose_spec (⟨m, rfl⟩ : ∃ m', σ m' = σ m))
        rw [this]

/-- **The arms attain `F`.** -/
theorem hull_arms (a : Fin d → ℕ) :
    volume (convexHull ℝ (Cubes.cregion (arms a))) = ENNReal.ofReal (F fun i => (a i : ℝ)) := by
  rw [polycube_hull_eq, F, ENNReal.ofReal_sum_of_nonneg (fun J _ => by positivity)]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [volume_hull_proj_eq, hull_sel_arms _ (Subtype.val_injective.comp J.equivFin.symm.injective),
    volume_coordSimplex _ (fun m => Nat.cast_nonneg _)]
  congr 2
  exact prod_sel J (fun i => (a i : ℝ))

/-- **The maximum hull volume of a polycube** (Theorem 1 of Part I, every dimension). -/
theorem polycube_max (hd : 0 < d) (n : ℕ) (hn : 1 ≤ n) :
    (∀ S : Finset (Fin d → ℤ), IsPolycube S → S.card = n →
      volume (convexHull ℝ (Cubes.cregion S)) ≤ ENNReal.ofReal (F fun i => (bal d (n - 1) i : ℝ)))
    ∧ ∃ S : Finset (Fin d → ℤ), IsPolycube S ∧ S.card = n ∧
      volume (convexHull ℝ (Cubes.cregion S)) = ENNReal.ofReal (F fun i => (bal d (n - 1) i : ℝ)) := by
  refine ⟨fun S hS hc => hc ▸ polycube_bound hd hS, arms (bal d (n - 1)), isPolycube_arms _, ?_,
    hull_arms _⟩
  rw [card_arms, sum_bal hd]; omega

end DiscreteGeometry.Dim
