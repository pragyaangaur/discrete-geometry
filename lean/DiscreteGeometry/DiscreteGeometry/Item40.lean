import DiscreteGeometry.Plane.Fan
import DiscreteGeometry.Polyhex.Bridge
import DiscreteGeometry.Polyhex.Walk

/-!
# Item 40 for polyhexes: the washtub attains Source's bound

The polyhex `tub i j k` is the path of `i + j + k + 1` cells that starts at `(0, 0)` and takes
`i` steps `(0, 1)`, then `j` steps `(1, 0)`, then `k` steps `(1, -1)` (axial coordinates). The
washtub with `n` cells takes `i = ⌊n/3⌋`, `j = ⌊(n+1)/3⌋`, `k = ⌊(n-1)/3⌋`.

* `tub_polyhex`, `tub_card`: it is a polyhex with `i + j + k + 1` cells.
* `tub_hull_ge`: when `k ≤ 2i + j` and `i ≤ j + 2k + 1`, the hull of its region has area at least
  `(3ij + 3ik + 3jk + 6i + 8j + 6k + 6)/6` hexagons. The proof places ten corners of the four
  cells at the ends of the runs in the hull and applies the fan bound.
* `washtub_hull`: the washtub with `n ≥ 1` cells has hull area exactly `⌈n² + 14n/3⌉ / 6`
  hexagons, using the upper bound `Polyhex.source_conjecture_sharp` (copied from Polyhex-Hull).
* `HexagonBounds.polyhex_max`: the same statement for regular hexagons in Euclidean coordinates.
-/

namespace Polyhex

open MeasureTheory Set Finset

lemma walk_adj (i j t : ℕ) : hexGraph.Adj (walk i j t) (walk i j (t + 1)) := by
  change walk i j (t + 1) - walk i j t ∈ units
  rw [walk_succ, add_sub_cancel_left]
  unfold std
  split_ifs <;> simp [units]

lemma walk_inj (i j : ℕ) {t t' : ℕ} (h : walk i j t = walk i j t') : t = t' := by
  unfold walk at h
  split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> omega

lemma tub_eq (i j : ℕ) (s : ℕ) :
    ((range (s + 1)).image (walk i j) : Set Cell) =
      walk i j '' {t | t ≤ s} := by
  ext c; simp [Nat.lt_succ_iff]

lemma walk_connected (i j : ℕ) (s : ℕ) :
    (hexGraph.induce (walk i j '' {t | t ≤ s})).Connected := by
  induction s with
  | zero =>
    have : walk i j '' {t | t ≤ 0} = {walk i j 0} := by
      ext c; simp
    rw [this]
    have h := SimpleGraph.induce_pair_connected_of_adj (walk_adj i j 0)
    have h' : (hexGraph.induce ({walk i j 0} : Set Cell)).Connected := by
      rw [SimpleGraph.connected_iff_exists_forall_reachable]
      refine ⟨⟨walk i j 0, rfl⟩, fun ⟨v, hv⟩ => ?_⟩
      have : v = walk i j 0 := hv
      subst this; rfl
    exact h'
  | succ s ih =>
    have : walk i j '' {t | t ≤ s + 1} =
        walk i j '' {t | t ≤ s} ∪ {walk i j s, walk i j (s + 1)} := by
      ext c
      simp only [Set.mem_image, Set.mem_setOf_eq, Set.mem_union, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨t, ht, rfl⟩
        rcases Nat.lt_or_ge t (s + 1) with h | h
        · exact Or.inl ⟨t, by omega, rfl⟩
        · right; right; rw [show t = s + 1 by omega]
      · rintro (⟨t, ht, rfl⟩ | rfl | rfl)
        · exact ⟨t, by omega, rfl⟩
        · exact ⟨s, by omega, rfl⟩
        · exact ⟨s + 1, le_rfl, rfl⟩
    rw [this]
    exact SimpleGraph.induce_union_connected ih.preconnected
      (SimpleGraph.induce_pair_connected_of_adj (walk_adj i j s)).preconnected
      ⟨walk i j s, ⟨s, Set.mem_setOf.mpr le_rfl, rfl⟩, Set.mem_insert _ _⟩

theorem tub_polyhex (i j k : ℕ) : IsPolyhex (tub i j k) := by
  refine ⟨⟨walk i j 0, mem_image_of_mem _ (by simp)⟩, ?_⟩
  unfold tub
  rw [tub_eq]
  exact walk_connected i j _

theorem tub_card (i j k : ℕ) : (tub i j k).card = i + j + k + 1 := by
  unfold tub
  rw [card_image_of_injOn (fun t _ t' _ h => walk_inj i j h), card_range]

lemma corner_mem (S : Finset Cell) {c : Cell} (hc : c ∈ S) {h : ℝ × ℝ} (hh : h ∈ hexVertices) :
    toPlane c + h ∈ convexHull ℝ (region S) := by
  apply subset_convexHull
  simp only [region, Set.mem_iUnion]
  exact ⟨c, hc, Set.vadd_mem_vadd_set (subset_convexHull ℝ _ hh)⟩

/-- The ten corners, in counterclockwise order from the lower left corner of the first cell. -/
noncomputable def tPt (i j k : ℕ) : ℕ → ℝ × ℝ
  | 0 => (-1/3, -1/3)
  | 1 => (1/3, -2/3)
  | 2 => ((j : ℝ) + k + 1/3, (i : ℝ) - k - 2/3)
  | 3 => ((j : ℝ) + k + 2/3, (i : ℝ) - k - 1/3)
  | 4 => ((j : ℝ) + k + 1/3, (i : ℝ) - k + 1/3)
  | 5 => ((j : ℝ) + 1/3, (i : ℝ) + 1/3)
  | 6 => ((j : ℝ) - 1/3, (i : ℝ) + 2/3)
  | 7 => (-1/3, (i : ℝ) + 2/3)
  | 8 => (-2/3, (i : ℝ) + 1/3)
  | _ => (-2/3, 1/3)

lemma tPt_det (i j k : ℕ) (h1 : k ≤ 2 * i + j) (h2 : i ≤ j + 2 * k + 1) : ∀ a b, 1 ≤ a → a < b →
    b ≤ 9 → 0 ≤ HullPlane.det2 (tPt i j k a - tPt i j k 0) (tPt i j k b - tPt i j k 0) := by
  have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have h1' : (k : ℝ) ≤ 2 * i + j := by exact_mod_cast h1
  have h2' : (i : ℝ) ≤ j + 2 * k + 1 := by exact_mod_cast h2
  intro a b ha hab hb
  have ha8 : a ≤ 8 := by omega
  interval_cases a <;> interval_cases b <;>
    simp only [tPt, HullPlane.det2, Prod.fst_sub, Prod.snd_sub] <;> ring_nf <;>
    first | positivity | linarith

lemma tPt_ne (i j k : ℕ) : ∀ a, 1 ≤ a → a ≤ 9 → tPt i j k a ≠ tPt i j k 0 := by
  have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  intro a ha ha9 heq
  have e1 := congrArg Prod.fst heq
  have e2 := congrArg Prod.snd heq
  interval_cases a <;> simp only [tPt] at e1 e2 <;> linarith

theorem tub_hull_ge (i j k : ℕ) (h1 : k ≤ 2 * i + j) (h2 : i ≤ j + 2 * k + 1) :
    ENNReal.ofReal (((3 * i * j + 3 * i * k + 3 * j * k + 6 * i + 8 * j + 6 * k + 6 : ℕ) : ℝ) / 6)
      ≤ volume (convexHull ℝ (region (tub i j k))) := by
  have hK : Convex ℝ (convexHull ℝ (region (tub i j k))) := convex_convexHull ℝ _
  have hw : ∀ t ≤ i + j + k, walk i j t ∈ tub i j k := fun t ht =>
    mem_image_of_mem _ (by simp; omega)
  have hO := hw 0 (by omega)
  have hC1 := hw i (by omega)
  have hC2 := hw (i + j) (by omega)
  have hE := hw (i + j + k) (by omega)
  have vO : toPlane (walk i j 0) = (0, 0) := by simp [walk, toPlane]
  have vC1 : toPlane (walk i j i) = (0, (i : ℝ)) := by simp [walk, toPlane]
  have vC2 : toPlane (walk i j (i + j)) = ((j : ℝ), (i : ℝ)) := by
    unfold walk toPlane
    split_ifs with ha hb
    · have hj0 : j = 0 := by omega
      subst hj0; simp
    · ext <;> push_cast <;> ring
    · omega
  have vE : toPlane (walk i j (i + j + k)) = ((j : ℝ) + k, (i : ℝ) - k) := by
    unfold walk toPlane
    split_ifs with ha hb
    · have hj : j = 0 := by omega
      have hk : k = 0 := by omega
      subst hj hk; simp
    · have hk : k = 0 := by omega
      subst hk; push_cast; ext <;> simp
    · push_cast; ext <;> simp <;> ring
  have hv : ∀ m : Fin 6, ((![(1/3, 1/3), (-1/3, 2/3), (-2/3, 1/3), (-1/3, -1/3), (1/3, -2/3),
      (2/3, -1/3)] : Fin 6 → ℝ × ℝ) m) ∈ hexVertices := by
    intro m; fin_cases m <;> simp [hexVertices]
  have hmem : ∀ t ≤ 9, tPt i j k t ∈ convexHull ℝ (region (tub i j k)) := by
    intro t ht
    interval_cases t
    · have := corner_mem _ hO (hv 3); rw [vO] at this; convert this using 1; ext <;> simp [tPt]
    · have := corner_mem _ hO (hv 4); rw [vO] at this; convert this using 1; ext <;> simp [tPt]
    · have := corner_mem _ hE (hv 4); rw [vE] at this; convert this using 1
      ext <;> simp [tPt] <;> ring
    · have := corner_mem _ hE (hv 5); rw [vE] at this; convert this using 1
      ext <;> simp [tPt] <;> ring
    · have := corner_mem _ hE (hv 0); rw [vE] at this; convert this using 1
      ext <;> simp [tPt] <;> ring
    · have := corner_mem _ hC2 (hv 0); rw [vC2] at this; convert this using 1
      ext <;> simp [tPt] <;> ring
    · have := corner_mem _ hC2 (hv 1); rw [vC2] at this; convert this using 1
      ext <;> simp [tPt] <;> ring
    · have := corner_mem _ hC1 (hv 1); rw [vC1] at this; convert this using 1
      ext <;> simp [tPt] <;> ring
    · have := corner_mem _ hC1 (hv 2); rw [vC1] at this; convert this using 1
      ext <;> simp [tPt] <;> ring
    · have := corner_mem _ hO (hv 2); rw [vO] at this; convert this using 1; ext <;> simp [tPt]
  have hf := HullPlane.fan_le_volume hK (tPt i j k) 9 hmem (tPt_det i j k h1 h2) (tPt_ne i j k)
  refine le_trans (le_of_eq ?_) hf
  congr 1
  rw [Finset.sum_Ico_eq_sum_range]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, tPt, HullPlane.det2, Prod.fst_sub,
    Prod.snd_sub]
  push_cast
  ring

lemma washtub_eq (n : ℕ) (hn : 1 ≤ n) :
    ((3 * (n / 3) * ((n + 1) / 3) + 3 * (n / 3) * ((n - 1) / 3) + 3 * ((n + 1) / 3) * ((n - 1) / 3)
      + 6 * (n / 3) + 8 * ((n + 1) / 3) + 6 * ((n - 1) / 3) + 6 : ℕ) : ℤ)
      = ⌈(n : ℝ) ^ 2 + 14 / 3 * n⌉ := by
  obtain ⟨m, r, hr, rfl⟩ : ∃ m r, r < 3 ∧ n = 3 * m + r := ⟨n / 3, n % 3, Nat.mod_lt _ (by norm_num),
    (Nat.div_add_mod n 3).symm⟩
  symm
  rw [Int.ceil_eq_iff]
  interval_cases r
  · obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [show (3 * (m + 1) + 0) / 3 = m + 1 by omega, show (3 * (m + 1) + 0 + 1) / 3 = m + 1 by omega,
      show (3 * (m + 1) + 0 - 1) / 3 = m by omega]
    push_cast; constructor <;> nlinarith
  · rw [show (3 * m + 1) / 3 = m by omega, show (3 * m + 1 + 1) / 3 = m by omega,
      show (3 * m + 1 - 1) / 3 = m by omega]
    push_cast; constructor <;> nlinarith
  · rw [show (3 * m + 2) / 3 = m by omega, show (3 * m + 2 + 1) / 3 = m + 1 by omega,
      show (3 * m + 2 - 1) / 3 = m by omega]
    push_cast; constructor <;> nlinarith

/-- **The washtub is extremal.** For `n ≥ 1` the washtub is a polyhex with `n` cells whose hull
has area exactly `⌈n² + 14n/3⌉ / 6` (hexagon area `1` in axial coordinates). -/
theorem washtub_hull (n : ℕ) (hn : 1 ≤ n) :
    IsPolyhex (washtub n) ∧ (washtub n).card = n ∧
      volume (convexHull ℝ (region (washtub n)))
        = ENNReal.ofReal ((⌈(n : ℝ) ^ 2 + 14 / 3 * n⌉ : ℝ) / 6) := by
  have hc : (washtub n).card = n := by
    unfold washtub; rw [tub_card]; omega
  refine ⟨tub_polyhex _ _ _, hc, le_antisymm ?_ ?_⟩
  · have := source_conjecture_sharp (washtub n) (tub_polyhex _ _ _)
    rwa [hc] at this
  · have h := tub_hull_ge (n / 3) ((n + 1) / 3) ((n - 1) / 3) (by omega) (by omega)
    have he := washtub_eq n hn
    have : ((3 * (n / 3) * ((n + 1) / 3) + 3 * (n / 3) * ((n - 1) / 3) +
        3 * ((n + 1) / 3) * ((n - 1) / 3) + 6 * (n / 3) + 8 * ((n + 1) / 3) + 6 * ((n - 1) / 3) + 6
        : ℕ) : ℝ) = ((⌈(n : ℝ) ^ 2 + 14 / 3 * n⌉ : ℤ) : ℝ) := by
      rw [← he, Int.cast_natCast]
    rw [this] at h
    exact h

end Polyhex

namespace HexagonBounds

open MeasureTheory

/-- **Item 40 for polyhexes, for every `n`.** For regular hexagons in Euclidean coordinates, the
largest area of the convex hull of a polyhex with `n ≥ 1` cells is `⌈n² + 14n/3⌉ / 6` hexagons:
every polyhex with `n` cells has at most this area, and the washtub has exactly this area. -/
theorem polyhex_max (n : ℕ) (hn : 1 ≤ n) :
    (∀ S : Finset (ℤ × ℤ), IsPolyhex S → S.card = n →
      volume (convexHull ℝ (region S))
        ≤ volume hexagon * ENNReal.ofReal ((⌈(n : ℝ) ^ 2 + 14 / 3 * n⌉ : ℝ) / 6)) ∧
    ∃ S : Finset (ℤ × ℤ), IsPolyhex S ∧ S.card = n ∧
      volume (convexHull ℝ (region S))
        = volume hexagon * ENNReal.ofReal ((⌈(n : ℝ) ^ 2 + 14 / 3 * n⌉ : ℝ) / 6) := by
  refine ⟨fun S hS hc => ?_, ?_⟩
  · have := source_conjecture_sharp' S hS
    rwa [hc] at this
  · obtain ⟨hP, hc, hv⟩ := Polyhex.washtub_hull n hn
    refine ⟨Polyhex.washtub n, (isPolyhex_iff _).mpr hP, hc, ?_⟩
    rw [volume_convexHull_region, hv]

end HexagonBounds
