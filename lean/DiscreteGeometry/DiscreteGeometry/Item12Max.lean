import DiscreteGeometry.DimGori
import DiscreteGeometry.Item12Gen

/-!
# Item 12 complete: the maximising star is never unique

For `k + 1` segments in `ℝ^k` with prescribed Euclidean lengths `l₀, …, l_k > 0` we show:

* `gsum_le_minors`: Gori's sum is at most `k! ∑ᵢ |Mᵢ|`, so `gori` gives
  `vol conv ≤ (1/k!) ∑ᵢ |Mᵢ(s)| = B(s)` for every connected system with directions `s`.
* `exists_max`: `B` has a maximiser on the families with the given lengths.
* `max_minor_ne`: a maximiser has no vanishing minor (Step 0 of the argument for item 12).
* `sign_norm`: flipping some vectors and reflecting the space gives a family `t` with the same
  lengths and `Mᵢ(t) = |Mᵢ(s)| > 0` (Step 1).
* `item12`: with `item12_general` the star and the alternating path built from `t` are two
  connected systems with the given lengths that both reach the largest hull volume; all segments
  of the star share a point, while non-consecutive segments of the path are disjoint, so no point
  lies on three of its segments and the two systems are not congruent.
-/

open MeasureTheory Set

namespace DiscreteGeometry.Dim

attribute [local instance] Classical.propDecidable

variable {k : ℕ}

/-! ### Gori's sum and the minors -/

lemma detF_perm (s : Fin (k + 1) → Fin k → ℝ) (i : Fin (k + 1)) (ρ : Equiv.Perm (Fin k)) :
    detF s (i.succAbove ∘ ρ) = Equiv.Perm.sign ρ * minor s i := by
  rw [detF, minor, ← Matrix.det_permute' ρ]
  rfl

lemma detF_eq_zero_of_not_inj (s : Fin (k + 1) → Fin k → ℝ) {σ : Fin k → Fin (k + 1)}
    (hσ : ¬ Function.Injective σ) : detF s σ = 0 := by
  obtain ⟨a, b, hab, hne⟩ : ∃ a b, σ a = σ b ∧ a ≠ b := by
    by_contra h; push Not at h; exact hσ fun a b hab => h a b hab
  exact Matrix.det_zero_of_column_eq hne fun j => by simp [hab]

lemma exists_missed {σ : Fin k → Fin (k + 1)} : ∃ i, ∀ c, σ c ≠ i := by
  by_contra h
  push Not at h
  have := Fintype.card_le_of_surjective σ fun i => (h i).imp fun _ h => h
  simp at this

lemma exists_perm_of_inj {σ : Fin k → Fin (k + 1)} (hσ : Function.Injective σ) :
    ∃ i : Fin (k + 1), ∃ ρ : Equiv.Perm (Fin k), σ = i.succAbove ∘ ρ := by
  obtain ⟨i, hi⟩ := exists_missed (σ := σ)
  have hex : ∀ c, ∃ m, i.succAbove m = σ c := fun c => Fin.exists_succAbove_eq (hi c)
  choose f hf using hex
  have hfi : Function.Injective f := fun a b hab => hσ (by rw [← hf a, ← hf b, hab])
  refine ⟨i, Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfi), ?_⟩
  funext c; exact (hf c).symm

lemma succAbove_comp_inj :
    Function.Injective fun p : Fin (k + 1) × Equiv.Perm (Fin k) => p.1.succAbove ∘ p.2 := by
  rintro ⟨i, ρ⟩ ⟨i', ρ'⟩ h
  simp only at h
  have hii : i = i' := by
    by_contra hne
    obtain ⟨m, hm⟩ := Fin.exists_succAbove_eq (Ne.symm hne)
    have := congrFun h (ρ.symm m)
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at this
    rw [hm] at this
    exact Fin.succAbove_ne i' _ this.symm
  subst hii
  have : ρ = ρ' := Equiv.ext fun c => Fin.succAbove_right_injective (congrFun h c)
  rw [this]

theorem gsum_le_minors (s : Fin (k + 1) → Fin k → ℝ) :
    gsum s Finset.univ ≤ k.factorial * ∑ i, |minor s i| := by
  set g : Fin (k + 1) × Equiv.Perm (Fin k) → (Fin k → Fin (k + 1)) := fun p => p.1.succAbove ∘ p.2
  have hpi : Fintype.piFinset (fun _ : Fin k => (Finset.univ : Finset (Fin (k + 1))))
      = Finset.univ := Fintype.piFinset_univ
  have h1 : gsum s Finset.univ = ∑ σ ∈ Finset.univ.image g, |detF s σ| := by
    rw [gsum, hpi]
    refine (Finset.sum_subset (Finset.subset_univ _) fun σ _ hσ => ?_).symm
    by_cases hinj : Function.Injective σ
    · obtain ⟨i, ρ, rfl⟩ := exists_perm_of_inj hinj
      exact absurd (Finset.mem_image.mpr ⟨(i, ρ), Finset.mem_univ _, rfl⟩) hσ
    · rw [detF_eq_zero_of_not_inj s hinj, abs_zero]
  rw [h1, Finset.sum_image fun a _ b _ h => succAbove_comp_inj h, Fintype.sum_prod_type]
  simp only [g, detF_perm, abs_mul, Finset.sum_const]
  have : ∀ ρ : Equiv.Perm (Fin k), |((Equiv.Perm.sign ρ : ℤ) : ℝ)| = 1 := fun ρ => by
    rcases Int.units_eq_one_or (Equiv.Perm.sign ρ) with h | h <;> simp [h]
  simp only [this, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
  exact le_rfl

/-! ### Step 0: a maximising family has no vanishing minor -/

/-- The sum of the absolute minors, `k! B(s)`. -/
noncomputable def bsum (s : Fin (k + 1) → Fin k → ℝ) : ℝ := ∑ i, |minor s i|

/-- The families with Euclidean lengths `lᵢ`. -/
def sph (l : Fin (k + 1) → ℝ) : Set (Fin (k + 1) → Fin k → ℝ) := {s | ∀ i, s i ⬝ᵥ s i = l i ^ 2}

lemma dot_le (a b : Fin k → ℝ) : a ⬝ᵥ b ≤ √(a ⬝ᵥ a) * √(b ⬝ᵥ b) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  have h2 : (a ⬝ᵥ b) ^ 2 ≤ (a ⬝ᵥ a) * (b ⬝ᵥ b) := by simpa [dotProduct, sq] using h
  calc a ⬝ᵥ b ≤ |a ⬝ᵥ b| := le_abs_self _
    _ = √((a ⬝ᵥ b) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ √((a ⬝ᵥ a) * (b ⬝ᵥ b)) := Real.sqrt_le_sqrt h2
    _ = √(a ⬝ᵥ a) * √(b ⬝ᵥ b) :=
        Real.sqrt_mul (Finset.sum_nonneg fun i _ => mul_self_nonneg (a i)) _

lemma minor_update_self (s : Fin (k + 1) → Fin k → ℝ) (j : Fin (k + 1)) (x : Fin k → ℝ) :
    minor (Function.update s j x) j = minor s j := by
  unfold minor
  congr 1
  ext a c
  simp [Function.update_of_ne (Fin.succAbove_ne j c)]

/-- The minor `Mₘ` is linear in the vector `s_j` for `m ≠ j`. -/
lemma minor_linear {n : ℕ} (s : Fin (n + 2) → Fin (n + 1) → ℝ) {m j : Fin (n + 2)} (hmj : m ≠ j) :
    ∃ w : Fin (n + 1) → ℝ, ∀ x, minor (Function.update s j x) m = x ⬝ᵥ w := by
  obtain ⟨c0, hc0⟩ := Fin.exists_succAbove_eq (Ne.symm hmj)
  set N : (Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    fun x => Matrix.of fun a c => Function.update s j x (m.succAbove c) a
  have hsub : ∀ x (r : Fin (n + 1)), (N x).submatrix r.succAbove c0.succAbove
      = (N 0).submatrix r.succAbove c0.succAbove := by
    intro x r
    ext a c
    have hne : m.succAbove (c0.succAbove c) ≠ j := by
      rw [← hc0]; exact fun h => Fin.succAbove_ne c0 c (Fin.succAbove_right_injective h)
    simp [N, Function.update_of_ne hne]
  refine ⟨fun r => (-1) ^ ((r : ℕ) + c0) * ((N 0).submatrix r.succAbove c0.succAbove).det, ?_⟩
  intro x
  change (N x).det = _
  rw [Matrix.det_succ_column _ c0, dotProduct]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [hsub]
  simp only [N, Matrix.of_apply, hc0, Function.update_self]
  ring

lemma abs_minor_swap (s : Fin (k + 1) → Fin k → ℝ) {i m : Fin (k + 1)} (him : i ≠ m) :
    |minor (Function.update s m (s i)) i| = |minor s m| := by
  set π : Fin k → Fin (k + 1) := fun c => if i.succAbove c = m then i else i.succAbove c
  have hfun : (fun c => Function.update s m (s i) (i.succAbove c)) = fun c => s (π c) := by
    funext c
    simp only [π]
    split_ifs with h
    · rw [h, Function.update_self]
    · rw [Function.update_of_ne h]
  have hπ : Function.Injective π := by
    intro a b hab
    simp only [π] at hab
    split_ifs at hab with ha hb hb
    · exact Fin.succAbove_right_injective (ha.trans hb.symm)
    · exact absurd hab.symm (Fin.succAbove_ne i b)
    · exact absurd hab (Fin.succAbove_ne i a)
    · exact Fin.succAbove_right_injective hab
  have hmiss : ∀ c, π c ≠ m := by
    intro c
    simp only [π]
    split_ifs with h
    · exact him
    · exact h
  obtain ⟨i', ρ, hρ⟩ := exists_perm_of_inj hπ
  have hi' : i' = m := by
    by_contra hne
    obtain ⟨z, hz⟩ := Fin.exists_succAbove_eq (Ne.symm hne)
    exact hmiss (ρ.symm z) (by rw [hρ]; simp [hz])
  subst hi'
  have h1 : minor (Function.update s i' (s i)) i = detF s π := by
    unfold minor detF
    congr 1
    ext a c
    exact congrFun (congrFun hfun c) a
  rw [h1, hρ, detF_perm, abs_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign ρ) with h | h <;> simp [h]

lemma bsum_update (s : Fin (k + 1) → Fin k → ℝ) (j : Fin (k + 1)) (x : Fin k → ℝ) :
    bsum (Function.update s j x)
      = |minor s j| + ∑ m ∈ Finset.univ.erase j, |minor (Function.update s j x) m| := by
  rw [bsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), minor_update_self]

/-- **The perturbation step.** At a maximiser, if `Mᵢ` vanishes then it vanishes for every
choice of `s_j`, `j ≠ i`. -/
lemma max_perturb {n : ℕ} {l : Fin (n + 2) → ℝ} {s : Fin (n + 2) → Fin (n + 1) → ℝ}
    (hs : s ∈ sph l) (hmax : ∀ s' ∈ sph l, bsum s' ≤ bsum s) {i j : Fin (n + 2)} (hij : i ≠ j)
    (h0 : minor s i = 0) (hl : 0 < l j) (x : Fin (n + 1) → ℝ) :
    minor (Function.update s j x) i = 0 := by
  have hw : ∀ m : Fin (n + 2), ∃ w : Fin (n + 1) → ℝ, m ≠ j →
      ∀ x, minor (Function.update s j x) m = x ⬝ᵥ w := by
    intro m
    by_cases h : m = j
    · exact ⟨0, fun h' => absurd h h'⟩
    · obtain ⟨w, hw⟩ := minor_linear s h; exact ⟨w, fun _ => hw⟩
  choose w hw using hw
  rw [hw i hij x]
  suffices hwi : w i = 0 by rw [hwi, dotProduct_zero]
  by_contra hwi
  have hNw : 0 < w i ⬝ᵥ w i := by
    obtain ⟨a, ha⟩ := Function.ne_iff.mp hwi
    calc (0 : ℝ) < w i a * w i a := mul_self_pos.mpr ha
      _ ≤ w i ⬝ᵥ w i := Finset.single_le_sum (f := fun b => w i b * w i b)
          (fun b _ => mul_self_nonneg _) (Finset.mem_univ a)
  have hsi : s j ⬝ᵥ w i = 0 := by
    rw [← hw i hij, Function.update_eq_self, h0]
  set E := Finset.univ.erase j
  set F : (Fin (n + 1) → ℝ) → ℝ := fun y => ∑ m ∈ E, |y ⬝ᵥ w m|
  have hF : ∀ y, bsum (Function.update s j y) = |minor s j| + F y := by
    intro y
    rw [bsum_update]
    congr 1
    exact Finset.sum_congr rfl fun m hm => by rw [hw m (Finset.ne_of_mem_erase hm)]
  set ε : Fin (n + 2) → ℝ := fun m => if m = i then 0 else if 0 ≤ s j ⬝ᵥ w m then 1 else -1
  set v := ∑ m ∈ E, ε m • w m
  set δ : ℝ := if 0 ≤ v ⬝ᵥ w i then 1 else -1
  set u := v + δ • w i
  have hδ : δ * δ = 1 := by simp only [δ]; split_ifs <;> norm_num
  have hδv : 0 ≤ δ * (v ⬝ᵥ w i) := by
    simp only [δ]; split_ifs with h <;> linarith
  have hiE : i ∈ E := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ _⟩
  have hsv : s j ⬝ᵥ v = F (s j) := by
    simp only [v, F, dotProduct_sum, dotProduct_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [ε]
    split_ifs with h1 h2
    · rw [h1, hsi]; simp
    · rw [abs_of_nonneg h2]; ring
    · rw [abs_of_neg (not_le.mp h2)]; ring
  have hNu : v ⬝ᵥ v < u ⬝ᵥ u := by
    have : u ⬝ᵥ u = v ⬝ᵥ v + 2 * (δ * (v ⬝ᵥ w i)) + δ * δ * (w i ⬝ᵥ w i) := by
      simp only [u, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        dotProduct_comm (w i) v]
      ring
    rw [this, hδ]; linarith
  have hvv : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun a _ => mul_self_nonneg (v a)
  have hupos : 0 < u ⬝ᵥ u := lt_of_le_of_lt hvv hNu
  set y := (l j / √(u ⬝ᵥ u)) • u
  have hy : y ⬝ᵥ y = l j ^ 2 := by
    simp only [y, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    have hpos := Real.sqrt_pos.mpr hupos
    have hsq := Real.sq_sqrt hupos.le
    calc l j / √(u ⬝ᵥ u) * (l j / √(u ⬝ᵥ u) * u ⬝ᵥ u)
        = l j ^ 2 * (u ⬝ᵥ u) / (√(u ⬝ᵥ u)) ^ 2 := by ring
      _ = l j ^ 2 := by rw [hsq]; field_simp
  have hFy : l j * √(u ⬝ᵥ u) ≤ F y := by
    have h1 : y ⬝ᵥ u = l j * √(u ⬝ᵥ u) := by
      simp only [y, smul_dotProduct, smul_eq_mul]
      have hpos := Real.sqrt_pos.mpr hupos
      rw [div_mul_eq_mul_div, div_eq_iff hpos.ne', mul_assoc, Real.mul_self_sqrt hupos.le]
    have e1 : ∑ m ∈ E, ε m * (y ⬝ᵥ w m) = ∑ m ∈ E.erase i, ε m * (y ⬝ᵥ w m) := by
      rw [← Finset.add_sum_erase E _ hiE]; simp [ε]
    have e2 : ∑ m ∈ E, (if m = i then δ else ε m) * (y ⬝ᵥ w m)
        = δ * (y ⬝ᵥ w i) + ∑ m ∈ E.erase i, ε m * (y ⬝ᵥ w m) := by
      rw [← Finset.add_sum_erase E _ hiE, if_pos rfl]
      congr 1
      exact Finset.sum_congr rfl fun m hm => by rw [if_neg (Finset.ne_of_mem_erase hm)]
    have h2 : y ⬝ᵥ u = ∑ m ∈ E, (if m = i then δ else ε m) * (y ⬝ᵥ w m) := by
      simp only [u, v, dotProduct_add, dotProduct_sum, dotProduct_smul, smul_eq_mul]
      rw [e1, e2]
      ring
    rw [← h1, h2]
    refine Finset.sum_le_sum fun m _ => ?_
    have hsg : ∀ c : ℝ, (c = 1 ∨ c = -1 ∨ c = 0) → ∀ z : ℝ, c * z ≤ |z| := by
      rintro c (rfl | rfl | rfl) z
      · simpa using le_abs_self z
      · simpa using neg_le_abs z
      · simp
    refine hsg _ ?_ _
    simp only [ε, δ]
    split_ifs <;> simp
  have hFs : F (s j) ≤ l j * √(v ⬝ᵥ v) := by
    rw [← hsv]
    refine (dot_le _ _).trans (le_of_eq ?_)
    rw [hs j, Real.sqrt_sq hl.le]
  have hlt : l j * √(v ⬝ᵥ v) < l j * √(u ⬝ᵥ u) :=
    mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt hvv hNu) hl
  have hmem : Function.update s j y ∈ sph l := by
    intro m
    by_cases hm : m = j
    · subst hm; rw [Function.update_self, hy]
    · rw [Function.update_of_ne hm]; exact hs m
  have := hmax _ hmem
  have hs0 : bsum s = |minor s j| + F (s j) := by
    have := hF (s j); rwa [Function.update_eq_self] at this
  rw [hF, hs0] at this
  linarith

/-- The family `l₀ e₀, …, l_n e_n, l_{n+1} e₀`, whose last minor is `l₀ ⋯ l_n > 0`. -/
noncomputable def fam0 {n : ℕ} (l : Fin (n + 2) → ℝ) : Fin (n + 2) → Fin (n + 1) → ℝ :=
  fun i => l i • Pi.single (Fin.lastCases (0 : Fin (n + 1)) id i) (1 : ℝ)

lemma fam0_mem {n : ℕ} (l : Fin (n + 2) → ℝ) : fam0 l ∈ sph l := by
  intro i
  simp [fam0, dotProduct, Pi.single_apply, sq]

lemma bsum_fam0_pos {n : ℕ} {l : Fin (n + 2) → ℝ} (hl : ∀ i, 0 < l i) : 0 < bsum (fam0 l) := by
  have h : minor (fam0 l) (Fin.last (n + 1)) = ∏ c : Fin (n + 1), l c.castSucc := by
    unfold minor
    rw [← Matrix.det_diagonal]
    congr 1
    ext a c
    by_cases h : a = c
    · subst h; simp [fam0, Fin.succAbove_last, Matrix.diagonal_apply]
    · simp [fam0, Fin.succAbove_last, Matrix.diagonal_apply, Pi.single_apply, h, Ne.symm h]
  have hp : 0 < minor (fam0 l) (Fin.last (n + 1)) := by
    rw [h]; exact Finset.prod_pos fun c _ => hl _
  calc (0 : ℝ) < |minor (fam0 l) (Fin.last (n + 1))| := abs_pos.mpr hp.ne'
    _ ≤ bsum (fam0 l) := Finset.single_le_sum (f := fun i => |minor (fam0 l) i|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ _)

/-- **Step 0.** A family that maximises `B` among the families with lengths `l` has no vanishing
minor. -/
theorem max_minor_ne {n : ℕ} {l : Fin (n + 2) → ℝ} (hl : ∀ i, 0 < l i)
    {s : Fin (n + 2) → Fin (n + 1) → ℝ} (hs : s ∈ sph l) (hmax : ∀ s' ∈ sph l, bsum s' ≤ bsum s)
    (i : Fin (n + 2)) : minor s i ≠ 0 := by
  intro h0
  have hall : ∀ m, minor s m = 0 := by
    intro m
    by_cases hm : m = i
    · rw [hm, h0]
    · have h1 := max_perturb hs hmax (Ne.symm hm) h0 (hl m) (s i)
      have h2 := abs_minor_swap s (Ne.symm hm)
      rw [h1, abs_zero] at h2
      exact abs_eq_zero.mp h2.symm
  have hb : bsum s = 0 := by simp [bsum, hall]
  have := hmax _ (fam0_mem l)
  linarith [bsum_fam0_pos hl]

lemma isCompact_sph {n : ℕ} (l : Fin (n + 2) → ℝ) : IsCompact (sph l) := by
  have hclosed : IsClosed (sph l) := by
    have : sph l = ⋂ i, {s : Fin (n + 2) → Fin (n + 1) → ℝ | s i ⬝ᵥ s i = l i ^ 2} := by
      ext s; simp [sph]
    rw [this]
    exact isClosed_iInter fun i => isClosed_eq (by unfold dotProduct; fun_prop) continuous_const
  refine Metric.isCompact_of_isClosed_isBounded hclosed ?_
  refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨∑ i, |l i|, fun s hs => ?_⟩
  rw [mem_closedBall_zero_iff]
  refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _)).mpr fun i => ?_
  refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _)).mpr fun a => ?_
  have h1 : s i a ^ 2 ≤ l i ^ 2 := by
    rw [← hs i]
    show s i a ^ 2 ≤ ∑ b, s i b * s i b
    rw [sq]
    exact Finset.single_le_sum (f := fun b => s i b * s i b) (fun b _ => mul_self_nonneg _)
      (Finset.mem_univ a)
  rw [Real.norm_eq_abs]
  exact (sq_le_sq.mp h1).trans
    (Finset.single_le_sum (f := fun j => |l j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))

lemma continuous_bsum {k : ℕ} : Continuous (bsum (k := k)) := by
  unfold bsum minor
  fun_prop

theorem exists_max {n : ℕ} (l : Fin (n + 2) → ℝ) :
    ∃ s ∈ sph l, ∀ s' ∈ sph l, bsum s' ≤ bsum s := by
  obtain ⟨s, hs, hmax⟩ := (isCompact_sph l).exists_isMaxOn ⟨fam0 l, fam0_mem l⟩
    continuous_bsum.continuousOn
  exact ⟨s, hs, fun s' hs' => hmax hs'⟩

/-! ### Step 1: sign normalisation -/

/-- `t_i = c ⊙ (εᵢ sᵢ)` with `εᵢ` the sign of `Mᵢ(s)` and `c` a reflection when needed. -/
noncomputable def signNorm {n : ℕ} (s : Fin (n + 2) → Fin (n + 1) → ℝ) :
    Fin (n + 2) → Fin (n + 1) → ℝ :=
  let ε : Fin (n + 2) → ℝ := fun i => if 0 ≤ minor s i then 1 else -1
  let P := ∏ i, ε i
  fun i a => (if a = 0 then P else 1) * (ε i * s i a)

lemma sq_sign (x : ℝ) : (if 0 ≤ x then (1 : ℝ) else -1) * (if 0 ≤ x then 1 else -1) = 1 := by
  split_ifs <;> norm_num

theorem signNorm_minor {n : ℕ} (s : Fin (n + 2) → Fin (n + 1) → ℝ) (i : Fin (n + 2)) :
    minor (signNorm s) i = |minor s i| := by
  set ε : Fin (n + 2) → ℝ := fun i => if 0 ≤ minor s i then 1 else -1
  set P := ∏ i, ε i
  have hP : P * P = 1 := by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_eq_one fun i _ => sq_sign _
  have hεi : ε i * ε i = 1 := sq_sign _
  have hsplit : P = ε i * ∏ m, ε (i.succAbove m) := Fin.prod_univ_succAbove ε i
  have hprod : ∏ m, ε (i.succAbove m) = ε i * P := by
    rw [hsplit, ← mul_assoc, hεi, one_mul]
  have hc : ∏ a : Fin (n + 1), (if a = 0 then P else 1) = P := by
    rw [Finset.prod_ite_eq' Finset.univ (0 : Fin (n + 1)) (fun _ => P)]; simp
  have h : minor (signNorm s) i = P * ((ε i * P) * minor s i) := by
    unfold minor signNorm
    simp only
    rw [show (Matrix.of fun j m => (if j = 0 then P else 1) * (ε (i.succAbove m) * s (i.succAbove m) j))
        = Matrix.of fun j m => (if j = 0 then P else 1) *
          (Matrix.of fun j m => ε (i.succAbove m) * s (i.succAbove m) j) j m from rfl,
      Matrix.det_mul_column, hc,
      show (Matrix.of fun j m => ε (i.succAbove m) * s (i.succAbove m) j)
        = Matrix.of fun j m => (fun m => ε (i.succAbove m)) m *
          (Matrix.of fun j m => s (i.succAbove m) j) j m from rfl,
      Matrix.det_mul_row, hprod]
  rw [h]
  have : P * (ε i * P) = ε i := by rw [mul_left_comm, hP, mul_one]
  rw [← mul_assoc, this]
  simp only [ε]
  split_ifs with hm
  · rw [abs_of_nonneg hm, one_mul]
  · rw [abs_of_neg (not_le.mp hm)]; ring

theorem signNorm_len {n : ℕ} (s : Fin (n + 2) → Fin (n + 1) → ℝ) (i : Fin (n + 2)) :
    signNorm s i ⬝ᵥ signNorm s i = s i ⬝ᵥ s i := by
  set ε : Fin (n + 2) → ℝ := fun i => if 0 ≤ minor s i then 1 else -1
  set P := ∏ i, ε i
  have hP : P * P = 1 := by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_eq_one fun i _ => sq_sign _
  have hεi : ε i * ε i = 1 := sq_sign _
  unfold signNorm dotProduct
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only
  have hc : (if a = 0 then P else 1) * (if a = 0 then P else 1) = 1 := by
    split_ifs
    · exact hP
    · norm_num
  calc (if a = 0 then P else 1) * (ε i * s i a) * ((if a = 0 then P else 1) * (ε i * s i a))
      = ((if a = 0 then P else 1) * (if a = 0 then P else 1)) * (ε i * ε i) * (s i a * s i a) := by
        ring
    _ = s i a * s i a := by rw [hc, hεi]; ring

/-! ### The two maximisers -/

lemma starDir_len {n : ℕ} (t : Fin (n + 2) → Fin (n + 1) → ℝ) (i : Fin (n + 2)) :
    starDir t i ⬝ᵥ starDir t i = t i ⬝ᵥ t i := by
  rcases (seg_shapes t i).2 with h | h <;> rw [h]
  simp

lemma star_preconnected {n : ℕ} (t : Fin (n + 2) → Fin (n + 1) → ℝ) :
    IsPreconnected (⋃ i, starSeg t i) :=
  isPreconnected_iUnion ⟨0, mem_iInter.mpr fun i => star_center t i⟩
    fun i => (convex_segment _ _).isPreconnected

lemma path_preconnected {n : ℕ} (t : Fin (n + 2) → Fin (n + 1) → ℝ) :
    IsPreconnected (⋃ u, pathSeg t u) := by
  refine IsPreconnected.iUnion_of_chain (fun u => (convex_segment _ _).isPreconnected) fun u => ?_
  induction u using Fin.lastCases with
  | last => rw [Fin.orderSucc_last, inter_self]; exact ⟨_, left_mem_segment ℝ _ _⟩
  | cast j =>
    rw [Fin.orderSucc_apply, Fin.lastCases_castSucc]
    refine ⟨pathPt t j.castSucc.succ, right_mem_segment ℝ _ _, ?_⟩
    rw [pathSeg, Fin.succ_castSucc]
    exact left_mem_segment ℝ _ _

/-- **Item 12.** For every `n ≥ 0` (dimension `n + 1`) and all lengths `l₀, …, l_{n+1} > 0`
there is a family `t` with these Euclidean lengths such that the star with segments
`[0, ±tᵢ]` and the alternating path with segments `[p_u, p_u + t_u]` are connected systems with
the given lengths, both have the largest hull volume among all connected systems
`⋃ [qᵢ, qᵢ + sᵢ]` with `|sᵢ| = lᵢ`, all segments of the star share a point, and non-consecutive
segments of the path are disjoint (so no point of the path lies on three segments, and for
`n ≥ 1` the two maximisers are not congruent). -/
theorem item12 (n : ℕ) (l : Fin (n + 2) → ℝ) (hl : ∀ i, 0 < l i) :
    ∃ t : Fin (n + 2) → Fin (n + 1) → ℝ,
      (∀ i, starDir t i ⬝ᵥ starDir t i = l i ^ 2) ∧ (∀ u, t u ⬝ᵥ t u = l u ^ 2) ∧
      (∀ u, pathSeg t u = segment ℝ (pathPt t u.castSucc) (pathPt t u.castSucc + t u)) ∧
      IsPreconnected (⋃ i, starSeg t i) ∧ IsPreconnected (⋃ u, pathSeg t u) ∧
      (∀ q s : Fin (n + 2) → Fin (n + 1) → ℝ, (∀ i, s i ⬝ᵥ s i = l i ^ 2) →
        IsPreconnected (⋃ i, segment ℝ (q i) (q i + s i)) →
        volume (convexHull ℝ (⋃ i, segment ℝ (q i) (q i + s i)))
          ≤ volume (convexHull ℝ (⋃ i, starSeg t i))) ∧
      volume (convexHull ℝ (⋃ u, pathSeg t u)) = volume (convexHull ℝ (⋃ i, starSeg t i)) ∧
      (∀ i, (0 : Fin (n + 1) → ℝ) ∈ starSeg t i) ∧
      (∀ a c : Fin (n + 2), (a : ℕ) + 2 ≤ c → Disjoint (pathSeg t a) (pathSeg t c)) := by
  obtain ⟨s, hs, hmax⟩ := exists_max l
  set t := signNorm s
  have hlen : ∀ i, t i ⬝ᵥ t i = l i ^ 2 := fun i => by rw [signNorm_len]; exact hs i
  have hpos : ∀ i, 0 < minor t i := fun i => by
    rw [signNorm_minor]; exact abs_pos.mpr (max_minor_ne hl hs hmax i)
  obtain ⟨hpath, hstar, hcen, hdisj⟩ := item12_general t hpos
  have hsum : ∑ i, minor t i = bsum s := by
    simp only [bsum, t, signNorm_minor]
  refine ⟨t, fun i => by rw [starDir_len, hlen], hlen,
    fun u => by rw [pathSeg, (seg_shapes t u).1], star_preconnected t, path_preconnected t,
    ?_, by rw [hpath, hstar], hcen, hdisj⟩
  intro q s' hs' hc
  refine (gori q s' hc).trans ?_
  rw [hstar, hsum]
  refine ENNReal.ofReal_le_ofReal ?_
  have hf : (0 : ℝ) < (n + 1).factorial := by exact_mod_cast Nat.factorial_pos _
  calc gsum s' Finset.univ / ((n + 1).factorial : ℝ) ^ 2
      ≤ ((n + 1).factorial * bsum s') / ((n + 1).factorial : ℝ) ^ 2 := by
        gcongr; exact gsum_le_minors s'
    _ = bsum s' / (n + 1).factorial := by field_simp
    _ ≤ bsum s / (n + 1).factorial := by gcongr; exact hmax s' hs'

end DiscreteGeometry.Dim
