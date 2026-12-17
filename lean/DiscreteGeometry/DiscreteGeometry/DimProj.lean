import DiscreteGeometry.Item07
import DiscreteGeometry.Item27

/-!
# Item 18: every coordinate projection of a maximal polycube is maximal

**Theorem (`proj_max`).** Let `P` be a `d`-polycube whose hull has the largest volume among all
polycubes with the same number of cells. Keep only the coordinates in a nonempty set `J` (given
by an injective `σ : Fin k → Fin d`) and identify cells with the same coordinates in `J`. The
result `π_J P` is a `k`-polycube whose hull again has the largest volume among all `k`-polycubes
with the same number of cells. Moreover `π_J P` has exactly `1 + ∑_{j ∈ J} a_j` cells, where `a`
is the growth vector of any growth order of `P` (`proj_card`).

Proof. Let `a` be a growth vector of `P` (the number of steps along each axis in a spanning tree).
Proposition C gives `vol ≤ F(a) ≤ F(balanced)`, and `F` is strictly below the balanced value
when two entries of `a` differ by two (`F_lt_bal`), so a maximiser has a balanced `a`. Lemma B
writes the volume as `∑_I vol(conv π_I C)`, and Lemma 1 bounds the term for `I` by
`∏_{i ∈ I} a_i / |I|!`; these bounds add up to `F(a)`, which is the volume, so every term is
equal to its bound. The terms of Lemma B for `π_J P` are the terms of `P` for the sets `I ⊆ J`,
so `π_J P` has volume `F(a|_J)`. A growth order of `P` projects to a growth order of `π_J P`
with growth vector `b ≤ a|_J` (`GrownZ.proj`), and Proposition C for `π_J P` gives
`F(a|_J) ≤ F(b)`. Since `F` increases by at least one for each unit added to an entry
(`F_add_le`), `b = a|_J`. Finally `a|_J` is balanced, so `F(a|_J)` is the balanced value for its
sum (`F_balanced`), which is the largest volume for `1 + ∑_{j ∈ J} a_j` cells.

For `d = 3` this gives `item18`: each of the three coordinate projections of a maximal polycube
is a polyomino with the largest hull area for its number of cells. This proves the corrected
structural statement proposed in the argument for item 18, in the stronger form "every coordinate
projection" and in every dimension.
-/

open MeasureTheory Set

namespace DiscreteGeometry.Dim

attribute [local instance] Classical.propDecidable

variable {d k : ℕ}

/-- The cells of `S` with only the coordinates selected by `σ` kept. -/
def selZ (σ : Fin k → Fin d) (S : Finset (Fin d → ℤ)) : Finset (Fin k → ℤ) :=
  S.image fun c => c ∘ σ

/-- A growth order of `S` projects to a growth order of `selZ σ S` with fewer steps. -/
lemma GrownZ.proj {σ : Fin k → Fin d} (hσ : Function.Injective σ) {S : Finset (Fin d → ℤ)}
    {a : Fin d → ℕ} (h : GrownZ S a) :
    ∃ b : Fin k → ℕ, GrownZ (selZ σ S) b ∧ ∀ m, b m ≤ a (σ m) := by
  induction h with
  | single c =>
    refine ⟨0, ?_, fun m => Nat.zero_le _⟩
    have : selZ σ {c} = {c ∘ σ} := by simp [selZ]
    rw [this]; exact GrownZ.single _
  | @step S a h q hq i s hs hnew ih =>
    obtain ⟨b, hb, hba⟩ := ih
    have himg : selZ σ (insert (q + s • Pi.single i 1) S)
        = insert ((q + s • Pi.single i 1) ∘ σ) (selZ σ S) := by
      simp [selZ, Finset.image_insert]
    have hqm : q ∘ σ ∈ selZ σ S := Finset.mem_image_of_mem (fun c => c ∘ σ) hq
    by_cases hi : ∃ m, σ m = i
    · obtain ⟨m, rfl⟩ := hi
      have he : (q + s • Pi.single (σ m) 1) ∘ σ = q ∘ σ + s • Pi.single m 1 := by
        funext m'
        by_cases hm : m' = m
        · subst hm; simp
        · simp [hσ.ne hm, hm]
      by_cases hmem : q ∘ σ + s • Pi.single m 1 ∈ selZ σ S
      · refine ⟨b, ?_, fun m' => ?_⟩
        · rw [himg, he, Finset.insert_eq_of_mem hmem]; exact hb
        · have := hba m'; simp only [Pi.add_apply]; omega
      · refine ⟨b + Pi.single m 1, ?_, fun m' => ?_⟩
        · rw [himg, he]; exact hb.step hqm m s hs hmem
        · have := hba m'
          by_cases hm : m' = m
          · subst hm; simp; omega
          · simp [hm, hσ.ne hm]; omega
    · push Not at hi
      have he : (q + s • Pi.single i 1) ∘ σ = q ∘ σ := by funext m'; simp [hi m']
      refine ⟨b, ?_, fun m' => ?_⟩
      · rw [himg, he, Finset.insert_eq_of_mem hqm]; exact hb
      · have := hba m'; simp only [Pi.add_apply]; omega

/-- `F` grows by at least the total increase of the entries. -/
lemma F_add_le {a b : Fin d → ℝ} (hb : 0 ≤ b) (hab : b ≤ a) : F b + ∑ i, (a i - b i) ≤ F a := by
  have hg : ∀ J : Finset (Fin d), 0 ≤ (∏ j ∈ J, a j) / (J.card.factorial : ℝ)
      - (∏ j ∈ J, b j) / (J.card.factorial : ℝ) := by
    intro J
    rw [sub_nonneg]
    exact div_le_div_of_nonneg_right (Finset.prod_le_prod₀ (fun j _ => hb j) (fun j _ => hab j))
      (by positivity)
  have hsing : ∑ i, (a i - b i) = ∑ J ∈ Finset.univ.map ⟨fun i : Fin d => ({i} : Finset (Fin d)),
      Finset.singleton_injective⟩, ((∏ j ∈ J, a j) / (J.card.factorial : ℝ)
        - (∏ j ∈ J, b j) / (J.card.factorial : ℝ)) := by
    rw [Finset.sum_map]; simp
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ
    (Finset.univ.map ⟨fun i : Fin d => ({i} : Finset (Fin d)), Finset.singleton_injective⟩))
    (fun J _ _ => hg J)
  rw [← hsing] at hle
  have h2 : ∑ J : Finset (Fin d), ((∏ j ∈ J, a j) / (J.card.factorial : ℝ)
      - (∏ j ∈ J, b j) / (J.card.factorial : ℝ)) = F a - F b := by
    unfold F; rw [Finset.sum_sub_distrib]
  linarith

/-- A vector whose entries differ by at most one. -/
def Balanced (b : Fin d → ℕ) : Prop := ∀ i j, b i ≤ b j + 1

lemma F_balanced_eq : ∀ (N : ℕ) (b c : Fin d → ℕ), Balanced b → Balanced c →
    ∑ i, b i = ∑ i, c i → (Finset.univ.filter fun i => b i ≠ c i).card = N →
    F (fun i => (b i : ℝ)) = F (fun i => (c i : ℝ)) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro b c hb hc hsum hN
    by_cases hbc : b = c
    · rw [hbc]
    obtain ⟨i, hi⟩ : ∃ i, c i < b i := by
      by_contra h
      push Not at h
      have hle : ∀ i ∈ Finset.univ, b i ≤ c i := fun i _ => h i
      obtain ⟨j, hj⟩ : ∃ j, b j ≠ c j := by
        by_contra h'; push Not at h'; exact hbc (funext h')
      have := Finset.sum_lt_sum hle ⟨j, Finset.mem_univ _, lt_of_le_of_ne (h j) hj⟩
      omega
    obtain ⟨j, hj⟩ : ∃ j, b j < c j := by
      by_contra h
      push Not at h
      have := Finset.sum_lt_sum (fun j _ => h j) ⟨i, Finset.mem_univ _, hi⟩
      omega
    have h1 := hb i j
    have h2 := hc j i
    have hij : i ≠ j := by rintro rfl; omega
    set b' := b ∘ Equiv.swap i j
    have hF : F (fun x => (b' x : ℝ)) = F (fun x => (b x : ℝ)) :=
      F_perm (Equiv.swap i j) (fun x => (b x : ℝ))
    have hb'i : b' i = c i := by simp [b']; omega
    have hb'j : b' j = c j := by simp [b']; omega
    have hb' : Balanced b' := fun x y => hb _ _
    have hsum' : ∑ x, b' x = ∑ x, c x := by
      rw [← hsum]; exact Equiv.sum_comp (Equiv.swap i j) b
    have hsub : (Finset.univ.filter fun x => b' x ≠ c x)
        ⊆ ((Finset.univ.filter fun x => b x ≠ c x).erase i) := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      refine Finset.mem_erase.mpr ⟨?_, ?_⟩
      · rintro rfl; exact hx hb'i
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hxj : x = j
        · subst hxj; exact absurd hb'j hx
        · have hxi : x ≠ i := by rintro rfl; exact hx hb'i
          have : b' x = b x := by
            simp only [b', Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hxi hxj]
          rwa [this] at hx
    have hlt : (Finset.univ.filter fun x => b' x ≠ c x).card < N := by
      rw [← hN]
      refine lt_of_le_of_lt (Finset.card_le_card hsub) (Finset.card_erase_lt_of_mem ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [← hF]
    exact ih _ hlt b' c hb' hc hsum' rfl

/-- A balanced vector has the balanced value of `F` for its sum. -/
lemma F_balanced (hd : 0 < d) {b : Fin d → ℕ} (hb : Balanced b) :
    F (fun i => (b i : ℝ)) = F (fun i => (bal d (∑ i, b i) i : ℝ)) :=
  F_balanced_eq _ b _ hb (bal_le hd _) (sum_bal hd _).symm rfl

/-- If `t ≤ T` termwise and the sums satisfy `∑ T ≤ ∑ t < ⊤`, then `t = T` termwise. -/
lemma eq_of_sum_le {ι : Type*} (s : Finset ι) {t T : ι → ENNReal} (ht : ∀ i ∈ s, t i ≤ T i)
    (hfin : ∑ i ∈ s, t i ≠ ⊤) (hsum : ∑ i ∈ s, T i ≤ ∑ i ∈ s, t i) : ∀ i ∈ s, t i = T i := by
  have hsplit : ∑ i ∈ s, T i = ∑ i ∈ s, t i + ∑ i ∈ s, (T i - t i) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i hi => (add_tsub_cancel_of_le (ht i hi)).symm
  rw [hsplit] at hsum
  have h0 : ∑ i ∈ s, (T i - t i) ≤ 0 :=
    ENNReal.le_of_add_le_add_left hfin (by simpa using hsum)
  have h0' := le_antisymm h0 zero_le
  rw [Finset.sum_eq_zero_iff] at h0'
  intro i hi
  exact le_antisymm (ht i hi) (tsub_eq_zero_iff_le.mp (h0' i hi))

/-- The hull of `toRd '' selZ σ S` is the image of the hull of `toRd '' S` under `sel σ`. -/
lemma toRd_selZ (σ : Fin k → Fin d) (S : Finset (Fin d → ℤ)) :
    Cubes.toRd '' ((selZ σ S : Finset _) : Set (Fin k → ℤ))
      = sel σ '' (Cubes.toRd '' (S : Set (Fin d → ℤ))) := by
  rw [selZ, Finset.coe_image, image_image, image_image]
  rfl

/-- The Lemma B terms of a projection are Lemma B terms of the polycube. -/
lemma term_selZ {σ : Fin k → Fin d} (hσ : Function.Injective σ) (S : Finset (Fin d → ℤ))
    (J : Finset (Fin k)) :
    volume (convexHull ℝ (proj J '' (Cubes.toRd '' ((selZ σ S : Finset _) : Set (Fin k → ℤ)))))
      = volume (convexHull ℝ (proj (J.map ⟨σ, hσ⟩) '' (Cubes.toRd '' (S : Set (Fin d → ℤ))))) := by
  set τ : Fin J.card → Fin k := Subtype.val ∘ J.equivFin.symm
  have hτ : Function.Injective τ := Subtype.val_injective.comp J.equivFin.symm.injective
  let f : Fin J.card → {j // j ∈ J.map ⟨σ, hσ⟩} := fun m =>
    ⟨σ (τ m), Finset.mem_map_of_mem _ (J.equivFin.symm m).2⟩
  have hf : Function.Bijective f := by
    refine ⟨fun m m' h => hτ (hσ (congrArg Subtype.val h)), fun ⟨j, hj⟩ => ?_⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hj
    refine ⟨J.equivFin ⟨x, hx⟩, Subtype.ext ?_⟩
    simp [f, τ]
  rw [volume_hull_proj_eq, toRd_selZ, image_image,
    volume_hull_proj_eq' _ (Equiv.ofBijective f hf)]
  rfl

/-- **Projections of maximisers.** -/
theorem proj_max_aux (hd : 0 < d) {S : Finset (Fin d → ℤ)}
    (hmax : volume (convexHull ℝ (Cubes.cregion S))
      = ENNReal.ofReal (F fun i => (bal d (S.card - 1) i : ℝ)))
    (hk : 0 < k) {σ : Fin k → Fin d} (hσ : Function.Injective σ) {a : Fin d → ℕ}
    (ha : GrownZ S a) :
    IsPolycube (selZ σ S) ∧ (selZ σ S).card = ∑ m, a (σ m) + 1 ∧
      volume (convexHull ℝ (Cubes.cregion (selZ σ S)))
        = ENNReal.ofReal (F fun i => (bal k ((selZ σ S).card - 1) i : ℝ)) := by
  have hsumS : S.card - 1 = ∑ i, a i := by rw [ha.card]; simp
  -- the growth vector is balanced
  have hbal : Balanced a := by
    intro i j
    by_contra hc
    push Not at hc
    have hlt := F_lt_bal hd (S.card - 1) a hsumS.symm (i := i) (j := j) (by omega)
    have hle := (propC_F ha)
    rw [hmax, ENNReal.ofReal_le_ofReal_iff (F_nonneg' a)] at hle
    linarith
  -- every Lemma B term is extremal
  set t : Finset (Fin d) → ENNReal := fun J =>
    volume (convexHull ℝ (proj J '' (Cubes.toRd '' (S : Set (Fin d → ℤ)))))
  set T : Finset (Fin d) → ENNReal := fun J =>
    ENNReal.ofReal ((∏ j ∈ J, (a j : ℝ)) / (J.card.factorial : ℝ))
  have htT : ∀ J ∈ Finset.univ, t J ≤ T J := by
    intro J _
    simp only [t, T]
    rw [volume_hull_proj_eq]
    have hg := (ha.grown).select (σ := Subtype.val ∘ J.equivFin.symm)
      (Subtype.val_injective.comp J.equivFin.symm.injective)
    have := lemma1 J.card hg
    rw [Finset.coe_image, Finset.coe_image] at this
    rw [prod_sel] at this
    exact this
  have hFa : F (fun i => (a i : ℝ)) = F (fun i => (bal d (S.card - 1) i : ℝ)) := by
    rw [hsumS]; exact F_balanced hd hbal
  have hsumt : ∑ J, t J = ENNReal.ofReal (F fun i => (a i : ℝ)) := by
    rw [hFa, ← hmax, polycube_hull_eq]
  have hsumT : ∑ J, T J = ENNReal.ofReal (F fun i => (a i : ℝ)) := by
    rw [F, ENNReal.ofReal_sum_of_nonneg (fun J _ => by positivity)]
  have heq := eq_of_sum_le Finset.univ htT (by rw [hsumt]; exact ENNReal.ofReal_ne_top)
    (by rw [hsumt, hsumT])
  -- the volume of the projection
  have hvol : volume (convexHull ℝ (Cubes.cregion (selZ σ S)))
      = ENNReal.ofReal (F fun m => (a (σ m) : ℝ)) := by
    rw [polycube_hull_eq, F, ENNReal.ofReal_sum_of_nonneg (fun J _ => by positivity)]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [term_selZ hσ, show volume (convexHull ℝ (proj (J.map ⟨σ, hσ⟩) ''
      (Cubes.toRd '' (S : Set (Fin d → ℤ))))) = t (J.map ⟨σ, hσ⟩) from rfl,
      heq _ (Finset.mem_univ _)]
    simp only [T, Finset.prod_map, Finset.card_map]
    rfl
  -- the projected growth order has the full growth vector
  obtain ⟨b, hb, hba⟩ := ha.proj hσ
  have hFb := propC_F hb
  rw [hvol, ENNReal.ofReal_le_ofReal_iff (F_nonneg' b)] at hFb
  have hadd := F_add_le (a := fun m => (a (σ m) : ℝ)) (b := fun m => (b m : ℝ))
    (fun m => Nat.cast_nonneg _) (fun m => by simp only; exact_mod_cast hba m)
  have hzero : ∑ m, ((a (σ m) : ℝ) - b m) = 0 := by
    have : 0 ≤ ∑ m, ((a (σ m) : ℝ) - b m) :=
      Finset.sum_nonneg fun m _ => by have := hba m; simp only [sub_nonneg]; exact_mod_cast this
    linarith
  have hbeq : ∀ m, b m = a (σ m) := by
    intro m
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun m _ => by
      have := hba m; simp only [sub_nonneg]; exact_mod_cast this)).mp hzero m (Finset.mem_univ _)
    have h' : (b m : ℝ) = a (σ m) := by linarith
    exact_mod_cast h'
  have hcard : (selZ σ S).card = ∑ m, a (σ m) + 1 := by
    rw [hb.card]; simp [hbeq]
  refine ⟨DiscreteGeometry.Item27.GrownZ.isPolycube hb, hcard, ?_⟩
  rw [hvol, hcard, Nat.add_sub_cancel]
  congr 1
  exact F_balanced hk (fun x y => hbal _ _)

/-- **Every coordinate projection of a maximal polycube is a maximal polycube.** -/
theorem proj_max (hd : 0 < d) {S : Finset (Fin d → ℤ)} (hS : IsPolycube S)
    (hmax : volume (convexHull ℝ (Cubes.cregion S))
      = ENNReal.ofReal (F fun i => (bal d (S.card - 1) i : ℝ)))
    (hk : 0 < k) {σ : Fin k → Fin d} (hσ : Function.Injective σ) :
    IsPolycube (selZ σ S) ∧
      volume (convexHull ℝ (Cubes.cregion (selZ σ S)))
        = ENNReal.ofReal (F fun i => (bal k ((selZ σ S).card - 1) i : ℝ)) := by
  obtain ⟨a, ha⟩ := polycube_grown hS
  obtain ⟨h1, -, h3⟩ := proj_max_aux hd hmax hk hσ ha
  exact ⟨h1, h3⟩

/-- **The size of a projection of a maximiser.** For every growth order of a maximal polycube,
the projection to the coordinates selected by `σ` has `1 + ∑ₘ a(σ m)` cells. -/
theorem proj_card (hd : 0 < d) {S : Finset (Fin d → ℤ)}
    (hmax : volume (convexHull ℝ (Cubes.cregion S))
      = ENNReal.ofReal (F fun i => (bal d (S.card - 1) i : ℝ)))
    (hk : 0 < k) {σ : Fin k → Fin d} (hσ : Function.Injective σ) {a : Fin d → ℕ}
    (ha : GrownZ S a) : (selZ σ S).card = ∑ m, a (σ m) + 1 :=
  (proj_max_aux hd hmax hk hσ ha).2.1

/-- **Item 18 in three dimensions.** Forgetting any one coordinate of a maximal 3D polycube gives
a polyomino with the largest hull area for its number of cells. -/
theorem item18 {S : Finset (Fin 3 → ℤ)} (hS : IsPolycube S)
    (hmax : volume (convexHull ℝ (Cubes.cregion S))
      = ENNReal.ofReal (F fun i => (bal 3 (S.card - 1) i : ℝ)))
    (i : Fin 3) :
    IsPolycube (selZ i.succAbove S) ∧
      volume (convexHull ℝ (Cubes.cregion (selZ i.succAbove S)))
        = ENNReal.ofReal (F fun j => (bal 2 ((selZ i.succAbove S).card - 1) j : ℝ)) :=
  proj_max (by norm_num) hS hmax (by norm_num) (Fin.succAbove_right_injective)

end DiscreteGeometry.Dim
