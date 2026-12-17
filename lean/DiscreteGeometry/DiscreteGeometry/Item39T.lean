import DiscreteGeometry.Item39S

/-!
# Item 39: every minimiser has a translate in normal form

Translation preserves connectivity, the number of cells and the hull area. So every polyhex with
the least hull area has a translate in normal form that is again a minimiser, and
`all_minimisers_sym_count` extends `minimisers_sym_count` to all minimisers, in any position.
-/

namespace DiscreteGeometry.Item39T

open DiscreteGeometry.Item25 DiscreteGeometry.Item39C DiscreteGeometry.Item39S Polyhex MeasureTheory
open scoped Pointwise

lemma region_translate (S : Finset Cell) (t : Cell) :
    region (S.image (· + t)) = toPlane t +ᵥ region S := by
  ext p
  simp only [region, Finset.mem_image, Set.mem_iUnion, Set.mem_vadd_set, exists_prop]
  constructor
  · rintro ⟨c, ⟨d, hd, rfl⟩, q, hq, rfl⟩
    refine ⟨toPlane d +ᵥ q, ⟨d, hd, q, hq, rfl⟩, ?_⟩
    simp only [vadd_eq_add, toPlane]
    ext <;> simp
    all_goals (try ring)
  · rintro ⟨r, ⟨d, hd, q, hq, rfl⟩, rfl⟩
    refine ⟨d + t, ⟨d, hd, rfl⟩, q, hq, ?_⟩
    simp only [vadd_eq_add, toPlane]
    ext <;> simp
    all_goals (try ring)

lemma volume_translate (S : Finset Cell) (t : Cell) :
    volume (convexHull ℝ (region (S.image (· + t)))) = volume (convexHull ℝ (region S)) := by
  rw [region_translate, convexHull_vadd, measure_vadd]

lemma polyhex_translate {S : Finset Cell} (hS : IsPolyhex S) (t : Cell) :
    IsPolyhex (S.image (· + t)) := by
  refine ⟨hS.1.image _, ?_⟩
  have hsurj : Function.Surjective
      (fun c : (S : Set Cell) => (⟨c.1 + t, by simp [c.2]⟩ : ((S.image (· + t) : Finset Cell) :
        Set Cell))) := by
    rintro ⟨c, hc⟩
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hc
    exact ⟨⟨d, hd⟩, rfl⟩
  let f : hexGraph.induce (S : Set Cell) →g hexGraph.induce ((S.image (· + t) : Finset Cell) :
      Set Cell) :=
    { toFun := fun c => ⟨c.1 + t, by simp [c.2]⟩
      map_rel' := by
        intro a b h
        simp only [SimpleGraph.comap_adj, Function.Embedding.coe_subtype] at h ⊢
        change (b.1 + t) - (a.1 + t) ∈ units
        rw [add_sub_add_right_eq_sub]; exact h }
  have : Nonempty ((S.image (· + t) : Finset Cell) : Set Cell) := by
    obtain ⟨c, hc⟩ := hS.1
    exact ⟨⟨c + t, by simp [hc]⟩⟩
  exact SimpleGraph.Connected.mk (hS.2.preconnected.map f hsurj)

/-- **Every minimiser has a translate in normal form.** -/
theorem exists_normal {n : ℕ} {S : Finset Cell} (hS : IsPolyhex S) (hn : S.card = n)
    (hv : volume (convexHull ℝ (region S)) = ENNReal.ofReal (n + (Item39.lam n : ℝ) / 6)) :
    ∃ t : Cell, S.image (· + t) ∈ Minimisers n := by
  refine ⟨(-lo S Prod.fst, -lo S Prod.snd), polyhex_translate hS _, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (add_left_injective _), hn]
  · rw [volume_translate, hv]
  · rw [lo_add S hS.1 _ Prod.fst (fun c => by simp)]; simp
  · rw [lo_add S hS.1 _ Prod.snd (fun c => by simp)]; simp

lemma rotC_add (a b : Cell) : rotC (a + b) = rotC a + rotC b := by
  simp only [rotC, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, Prod.mk.injEq]; constructor <;> ring

lemma gC_add (k : ℕ) (e : Bool) (a b : Cell) : gC k e (a + b) = gC k e a + gC k e b := by
  have h0 : (if e then reflC (a + b) else a + b) =
      (if e then reflC a else a) + (if e then reflC b else b) := by
    cases e <;> simp [reflC]
  induction k with
  | zero => simpa [gC] using h0
  | succ k ih =>
    simp only [gC, Function.iterate_succ_apply'] at ih ⊢
    rw [ih, rotC_add]

/-- **Theorem C for `n ≤ 40`, up to all symmetries, for all minimisers.** For `1 ≤ n ≤ 40` there
is a set `L` of polyhex minimisers with `n` cells, of the size given in Source's table `symTab`,
whose members are pairwise inequivalent, and every polyhex with `n` cells and hull area
`n + λ(n)/6` is equivalent to a member of `L`. -/
theorem all_minimisers_sym_count (n : ℕ) (h1 : 1 ≤ n) (h40 : n ≤ 40) :
    ∃ L : Finset (Finset Cell), L.card = Item39.symTab.getD (n - 1) 0 ∧
      (∀ T ∈ L, T ∈ Minimisers n) ∧ (∀ T ∈ L, ∀ T' ∈ L, Item39S.Equiv T T' → T = T') ∧
      ∀ S : Finset Cell, IsPolyhex S → S.card = n →
        volume (convexHull ℝ (region S)) = ENNReal.ofReal (n + (Item39.lam n : ℝ) / 6) →
          ∃ T ∈ L, Item39S.Equiv S T := by
  obtain ⟨L, hL, hmem, hsep, hcov⟩ := minimisers_sym_count n h1 h40
  refine ⟨L, hL, hmem, hsep, fun S hS hn hv => ?_⟩
  obtain ⟨t, ht⟩ := exists_normal hS hn hv
  obtain ⟨T, hT, k, e, u, hu⟩ := hcov _ ht
  refine ⟨T, hT, k, e, gC k e t + u, ?_⟩
  rw [hu, Finset.image_image, Finset.image_image, Finset.image_image]
  congr 1
  funext c
  simp only [Function.comp_apply, gC_add]
  abel

end DiscreteGeometry.Item39T
