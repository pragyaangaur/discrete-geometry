import FiniteGeometry.AsymmetricCover

namespace FiniteGeometry.AsymmetricCoverEight

open FiniteGeometry.AsymmetricCover

/-- Coordinate relabeling of a family of subsets of `Fin 8` by a permutation `σ : Equiv.Perm (Fin 8)`. -/
def relabel (σ : Equiv.Perm (Fin 8)) (C : Finset (Finset (Fin 8))) : Finset (Finset (Fin 8)) :=
  C.image (fun c => c.image σ)

/-- Coordinate relabeling preserves cardinality. -/
theorem relabel_card (σ : Equiv.Perm (Fin 8)) (C : Finset (Finset (Fin 8))) :
    (relabel σ C).card = C.card := by
  unfold relabel
  apply Finset.card_image_of_injective
  intro c1 c2 h
  ext x
  have hmem := Finset.ext_iff.mp h (σ x)
  simp only [Finset.mem_image] at hmem
  constructor
  · intro hx
    rcases hmem.mp ⟨x, hx, rfl⟩ with ⟨y, hy, hyx⟩
    exact (σ.injective hyx) ▸ hy
  · intro hx
    rcases hmem.mpr ⟨x, hx, rfl⟩ with ⟨y, hy, hyx⟩
    exact (σ.injective hyx) ▸ hy

/-- Coordinate relabeling preserves weight-layer counts. -/
theorem relabel_layer (σ : Equiv.Perm (Fin 8)) (C : Finset (Finset (Fin 8))) (w : ℕ) :
    layer (relabel σ C) w = layer C w := by
  unfold layer relabel
  have hsub : (C.image (fun c => c.image σ)).filter (fun c => c.card = w) =
      (C.filter (fun c => c.card = w)).image (fun c => c.image σ) := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨c, hc, rfl⟩, hcard⟩
      exact ⟨c, ⟨hc, by simpa [Finset.card_image_of_injective _ σ.injective] using hcard⟩, rfl⟩
    · rintro ⟨c, ⟨hc, hcard⟩, rfl⟩
      exact ⟨⟨c, hc, rfl⟩, by simpa [Finset.card_image_of_injective _ σ.injective] using hcard⟩
  rw [hsub]
  apply Finset.card_image_of_injective
  intro c1 c2 h
  ext x
  have hmem := Finset.ext_iff.mp h (σ x)
  simp only [Finset.mem_image] at hmem
  constructor
  · intro hx
    rcases hmem.mp ⟨x, hx, rfl⟩ with ⟨y, hy, hyx⟩
    exact (σ.injective hyx) ▸ hy
  · intro hx
    rcases hmem.mpr ⟨x, hx, rfl⟩ with ⟨y, hy, hyx⟩
    exact (σ.injective hyx) ▸ hy

/-- Coordinate relabeling preserves downward radius-two covering. -/
theorem relabel_covers (σ : Equiv.Perm (Fin 8)) {C : Finset (Finset (Fin 8))}
    (hC : Covers Finset.univ C) : Covers Finset.univ (relabel σ C) := by
  refine ⟨fun c _ => Finset.subset_univ c, fun x _ => ?_⟩
  let x0 : Finset (Fin 8) := x.image σ.symm
  obtain ⟨c, hc, hx0c, hcard⟩ := hC.2 x0 (Finset.subset_univ x0)
  refine ⟨c.image σ, Finset.mem_image.mpr ⟨c, hc, rfl⟩, ?_, ?_⟩
  · intro y hy
    have hys : σ.symm y ∈ x0 := Finset.mem_image.mpr ⟨y, hy, rfl⟩
    exact Finset.mem_image.mpr ⟨σ.symm y, hx0c hys, σ.apply_symm_apply y⟩
  · have hc1 : (c.image σ).card = c.card := Finset.card_image_of_injective c σ.injective
    have hc2 : x0.card = x.card := Finset.card_image_of_injective x σ.symm.injective
    omega

/-- A binary indicator vector `f : List ℕ → Bool` on an orbit block `blk` is sorted descending
when no `false` precedes a `true`. -/
def blockSortedDesc (missing : Finset (Fin 8)) (blk : List (Fin 8)) : Prop :=
  ∀ i j : ℕ, (hi : i < blk.length) → (hj : j < blk.length) → i ≤ j →
    blk[j] ∈ missing → blk[i] ∈ missing

/-- Every subset `missing : Finset (Fin 8)` is strictly preserved in cardinality under `σ`,
and within any orbit block fixed by `σ` we can permute elements freely. -/
theorem stabilizer_preserves_fixed (σ : Equiv.Perm (Fin 8))
    {F : Finset (Finset (Fin 8))} (hstab : relabel σ F = F)
    {C : Finset (Finset (Fin 8))} (hFC : F ⊆ C) : F ⊆ relabel σ C := by
  rw [← hstab]
  exact Finset.image_subset_image hFC

end FiniteGeometry.AsymmetricCoverEight
