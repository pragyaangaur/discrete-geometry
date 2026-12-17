import DiscreteGeometry.DimCavalieri
noncomputable section
namespace DiscreteGeometry.Dim
open Set MeasureTheory
variable {n : ℕ}
abbrev Space19 (n : ℕ) := Fin (n+1) → ℝ

def shadow (i : Fin (n+1)) (A B : Set (Space19 n)) : Set (Space19 n) :=
  {x | ∃ p ∈ A, ∃ q ∈ B, (∀ j, j ≠ i → p j = x j ∧ q j = x j) ∧ 2*x i = p i + q i}

lemma convex_shadow {A B : Set (Space19 n)} (ha : Convex ℝ A) (hb : Convex ℝ B)
    (i : Fin (n+1)) : Convex ℝ (shadow i A B) := by
  rintro x ⟨p,hp,q,hq,hx,ex⟩ y ⟨r,hr,s,hs,hy,ey⟩ a b h1 h2 h3
  refine ⟨_,ha hp hr h1 h2 h3,_,hb hq hs h1 h2 h3,?_,?_⟩
  · intro j hj
    simp [(hx j hj).1,(hx j hj).2,(hy j hj).1,(hy j hj).2]
  · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    linear_combination a*ex + b*ey

lemma mid_fib {A B K : Set (Space19 n)} (i : Fin (n+1)) (h : K ⊆ shadow i A B)
    (y : Fin n → ℝ) {t : ℝ} (ht : t ∈ fib i K y) :
    ∃ p ∈ fib i A y, ∃ q ∈ fib i B y, 2*t = p+q := by
  obtain ⟨p,hp,q,hq,he,ht'⟩ := h (show Fin.insertNth i t y ∈ K from ht)
  refine ⟨p i,?_,q i,?_,by simpa using ht'⟩
  · change Fin.insertNth i (p i) y ∈ A
    convert hp using 1
    funext j
    induction j using Fin.succAboveCases i with
    | x => simp
    | p k => simpa using (he _ (Fin.succAbove_ne i k)).1.symm
  · change Fin.insertNth i (q i) y ∈ B
    convert hq using 1
    funext j
    induction j using Fin.succAboveCases i with
    | x => simp
    | p k => simpa using (he _ (Fin.succAbove_ne i k)).2.symm

lemma fibre_mid_volume {A B K : Set ℝ} (ha : IsCompact A) (hb : IsCompact B) (hk : IsCompact K)
    (va : Convex ℝ A) (vb : Convex ℝ B) (vk : Convex ℝ K)
    (h : ∀ t ∈ K, ∃ p ∈ A, ∃ q ∈ B, 2*t = p+q) :
    volume K + volume K ≤ volume A + volume B := by
  rcases K.eq_empty_or_nonempty with he|hn
  · simp [he]
  obtain ⟨p,hp,q,hq,el⟩ := h _ (hk.sInf_mem hn)
  obtain ⟨r,hr,s,hs,eu⟩ := h _ (hk.sSup_mem hn)
  have ha' := eq_Icc_of_convex ha va ⟨p,hp⟩
  have hb' := eq_Icc_of_convex hb vb ⟨q,hq⟩
  have hk' := eq_Icc_of_convex hk vk hn
  have la := csInf_le ha.bddBelow hp
  have ua := le_csSup ha.bddAbove hr
  have lb := csInf_le hb.bddBelow hq
  have ub := le_csSup hb.bddAbove hs
  have a0 := le_csSup ha.bddAbove hp
  have b0 := le_csSup hb.bddAbove hq
  have k0 := le_csSup hk.bddAbove (hk.sInf_mem hn)
  rw [hk',ha',hb',Real.volume_Icc,Real.volume_Icc,Real.volume_Icc,
    ← ENNReal.ofReal_add (by linarith) (by linarith),← ENNReal.ofReal_add (by linarith) (by linarith)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

set_option maxHeartbeats 900000 in
theorem shadow_volume {A B K : Set (Space19 n)} (i : Fin (n+1))
    (ha : IsCompact A) (hb : IsCompact B) (hk : IsCompact K)
    (va : Convex ℝ A) (vb : Convex ℝ B) (vk : Convex ℝ K) (h : K ⊆ shadow i A B) :
    volume K + volume K ≤ volume A + volume B := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i
  have he : MeasurePreserving e volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i
  have key (L : Set (Space19 n)) (hl : IsCompact L) :
      volume L = ∫⁻ y, volume (fib i L y) := by
    have hm := e.symm.measurable hl.isClosed.measurableSet
    have : L = e ⁻¹' (e.symm ⁻¹' L) := by ext; simp
    conv_lhs => rw [this]
    rw [← MeasurableEquiv.map_apply,he.map_eq,Measure.volume_eq_prod,Measure.prod_apply_symm hm]
    congr 1
  have meas (L : Set (Space19 n)) (hl : IsCompact L) : Measurable (fun y => volume (fib i L y)) :=
    measurable_measure_prodMk_right (μ := (volume : Measure ℝ)) (e.symm.measurable hl.isClosed.measurableSet)
  rw [key K hk,key A ha,key B hb,← lintegral_add_left (meas K hk),← lintegral_add_left (meas A ha)]
  exact lintegral_mono fun y => fibre_mid_volume (isCompact_fib ha i y)
    (isCompact_fib hb i y) (isCompact_fib hk i y) (convex_fib va i y) (convex_fib vb i y)
    (convex_fib vk i y) (fun _ ht => mid_fib i h y ht)

theorem edge_midpoint (i : Fin (n+1)) (F G : Set (Space19 n)) (hf : F.Finite) (hg : G.Finite)
    (v : Space19 n) (hv : ∀ j, j ≠ i → v j = 0) :
    let H := fun s : ℝ => convexHull ℝ (F ∪ (fun x => x + s • v) '' G)
    volume (H 1) + volume (H 1) ≤ volume (H 0) + volume (H 2) := by
  let H := fun s : ℝ => convexHull ℝ (F ∪ (fun x => x + s • v) '' G)
  have hc (s : ℝ) : IsCompact (H s) := (hf.union (hg.image _)).isCompact_convexHull ℝ
  have hconv (s : ℝ) : Convex ℝ (H s) := convex_convexHull ℝ _
  apply shadow_volume i (hc 0) (hc 2) (hc 1) (hconv 0) (hconv 2) (hconv 1)
  apply convexHull_min _ (convex_shadow (hconv 0) (hconv 2) i)
  rintro x (hx|⟨y,hy,rfl⟩)
  · exact ⟨x,subset_convexHull ℝ _ (Or.inl hx),x,subset_convexHull ℝ _ (Or.inl hx),
      fun _ _ => ⟨rfl,rfl⟩,by ring⟩
  · refine ⟨_,subset_convexHull ℝ _ (Or.inr ⟨y,hy,rfl⟩),
      _,subset_convexHull ℝ _ (Or.inr ⟨y,hy,rfl⟩),?_,?_⟩
    · intro j hj; simp [hv j hj]
    · simp; ring

/-- Equality at the middle value of a finite affine upper bound forces equality at zero. -/
theorem contract_equality (i : Fin (n+1)) (F G : Set (Space19 n)) (hf : F.Finite) (hg : G.Finite)
    (v : Space19 n) (hv : ∀ j, j ≠ i → v j = 0) (a b : ℝ) :
    let W := fun s : ℝ => (volume (convexHull ℝ (F ∪ (fun x => x + s • v) '' G))).toReal
    W 0 ≤ a → W 2 ≤ a+2*b → W 1 = a+b → W 0 = a := by
  let H := fun s : ℝ => convexHull ℝ (F ∪ (fun x => x + s • v) '' G)
  have hf' (s : ℝ) : volume (H s) ≠ ⊤ :=
    ((hf.union (hg.image _)).isCompact_convexHull ℝ).measure_lt_top.ne
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf' 0,hf' 2⟩) (edge_midpoint i F G hf hg v hv)
  rw [ENNReal.toReal_add (hf' 1) (hf' 1),ENNReal.toReal_add (hf' 0) (hf' 2)] at h
  dsimp only [H] at h
  dsimp only
  intro ha hb he
  linarith
end DiscreteGeometry.Dim
