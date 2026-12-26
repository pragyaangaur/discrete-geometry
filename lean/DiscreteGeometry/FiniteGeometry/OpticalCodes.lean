import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! Contribution 32: weight-five optical orthogonal codes. -/

namespace FiniteGeometry.OpticalCodes

abbrev Block (v : ℕ) := Finset (ZMod v)
abbrev Family (v : ℕ) := Finset (Block v)
abbrev Event (v : ℕ) := Σ _ : Block v, ZMod v × ZMod v

/-- One event for every ordered pair of distinct points in a specified block. -/
def events {v : ℕ} (C : Family v) : Finset (Event v) :=
  C.sigma fun B => B.offDiag

def difference {v : ℕ} (e : Event v) : ZMod v := e.2.1 - e.2.2

/-- Weight five and injectivity of the directed-difference map. -/
def IsDifferenceCode {v : ℕ} (C : Family v) : Prop :=
  (∀ B ∈ C, B.card = 5) ∧ Set.InjOn difference (events C : Set (Event v))

/-- Correlation-one condition: any permitted cyclic shift has at most one
common position. Self-correlation at shift zero is excluded. -/
def CorrelationOne {v : ℕ} (C : Family v) : Prop :=
  ∀ B ∈ C, ∀ D ∈ C, ∀ d : ZMod v, B ≠ D ∨ d ≠ 0 →
    ∀ x ∈ B, ∀ y ∈ B, x-d ∈ D → y-d ∈ D → x = y

/-- The pointwise formulation is exactly the cardinality-one correlation bound. -/
theorem correlation_one_iff_card {v : ℕ} (C : Family v) :
    CorrelationOne C ↔ ∀ B ∈ C, ∀ D ∈ C, ∀ d : ZMod v, B ≠ D ∨ d ≠ 0 →
      (B.filter fun x => x-d ∈ D).card ≤ 1 := by
  classical
  constructor
  · intro h B hB D hD d hd
    apply Finset.card_le_one_iff.mpr
    intro x y hx hy
    have hx' := Finset.mem_filter.mp hx
    have hy' := Finset.mem_filter.mp hy
    exact h B hB D hD d hd x hx'.1 y hy'.1 hx'.2 hy'.2
  · intro h B hB D hD d hd x hx y hy hxd hyd
    exact Finset.card_le_one_iff.mp (h B hB D hD d hd)
      (Finset.mem_filter.mpr ⟨hx,hxd⟩) (Finset.mem_filter.mpr ⟨hy,hyd⟩)

/-- Difference injectivity is equivalent to the optical correlation condition. -/
theorem difference_injective_iff_correlation {v : ℕ} (C : Family v) :
    Set.InjOn difference (events C : Set (Event v)) ↔ CorrelationOne C := by
  classical
  constructor
  · intro h B hB D hD d hd x hx y hy hxd hyd
    by_contra hne
    have hne' : x-d ≠ y-d := by simpa using hne
    have eB : (⟨B, (x,y)⟩ : Event v) ∈ events C := by simp [events, hB, hx, hy, hne]
    have eD : (⟨D, (x-d,y-d)⟩ : Event v) ∈ events C := by simp [events, hD, hxd, hyd, hne']
    have heq := h eB eD (by simp [difference])
    have hblocks : B = D := congrArg Sigma.fst heq
    have hcoord : x = x-d := congrArg (fun e : Event v => e.2.1) heq
    have hshift : d = 0 := by
      have hh : x-d = x := hcoord.symm
      exact sub_eq_self.mp hh
    exact hd.elim (fun h => h hblocks) (fun h => h hshift)
  · intro h e he f hf heq
    obtain ⟨B, x, y⟩ := e
    obtain ⟨D, u, w⟩ := f
    have he' : B ∈ C ∧ x ∈ B ∧ y ∈ B ∧ x ≠ y := by simpa [events] using he
    have hf' : D ∈ C ∧ u ∈ D ∧ w ∈ D ∧ u ≠ w := by simpa [events] using hf
    rcases he' with ⟨hB,hx,hy,hne⟩
    rcases hf' with ⟨hD,hu,hw,_⟩
    change x-y = u-w at heq
    let d := x-u
    have hxd : x-d = u := by dsimp [d]; abel
    have hyd : y-d = w := by
      dsimp [d]
      calc
        y - (x-u) = u - (x-y) := by abel
        _ = u-(u-w) := by rw [heq]
        _ = w := by abel
    by_cases hd : B ≠ D ∨ d ≠ 0
    · exact (hne (h B hB D hD d hd x hx y hy (by simpa [hxd] using hu)
        (by simpa [hyd] using hw))).elim
    · push Not at hd
      have hxu : x = u := by simpa [hd.2] using hxd
      have hyw : y = w := by simpa [hd.2] using hyd
      cases hd.1
      cases hxu
      cases hyw
      rfl

/-- Number of directed-difference events in a family of weight-five blocks. -/
theorem events_card {v : ℕ} (C : Family v) (h : ∀ B ∈ C, B.card = 5) :
    (events C).card = C.card * 20 := by
  classical
  rw [events, Finset.card_sigma]
  calc
    ∑ B ∈ C, B.offDiag.card = ∑ B ∈ C, 20 := by
      apply Finset.sum_congr rfl
      intro B hB
      rw [Finset.offDiag_card, h B hB]
    _ = C.card * 20 := by simp

/-- The standard directed-difference packing bound. -/
theorem upper_bound {v : ℕ} [NeZero v] (C : Family v) (hC : IsDifferenceCode C) :
    C.card ≤ (v-1)/20 := by
  classical
  have hcard : ((events C).image difference).card = (events C).card :=
    Finset.card_image_iff.mpr hC.2
  have hsub : (events C).image difference ⊆ (Finset.univ : Finset (ZMod v)).erase 0 := by
    intro z hz
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hz
    have hne : e.2.1 ≠ e.2.2 := (Finset.mem_offDiag.mp (Finset.mem_sigma.mp he).2).2.2
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, difference]
    exact sub_ne_zero.mpr hne
  have hle := Finset.card_le_card hsub
  rw [hcard, events_card C hC.1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    ZMod.card] at hle
  omega

/-- A kernel-checkable certificate for a difference code. -/
theorem is_code_of_card_image {v : ℕ} (C : Family v) (hweight : ∀ B ∈ C, B.card = 5)
    (hcard : ((events C).image difference).card = (events C).card) : IsDifferenceCode C :=
  ⟨hweight, Finset.card_image_iff.mp hcard⟩

/-- A code attaining the packing bound has maximal cardinality. -/
def IsOptimal {v : ℕ} (C : Family v) : Prop :=
  IsDifferenceCode C ∧ ∀ D : Family v, IsDifferenceCode D → D.card ≤ C.card

/-- Optimality for the actual optical-correlation model. -/
theorem optimal_iff_correlation {v : ℕ} (C : Family v) : IsOptimal C ↔
    ((∀ B ∈ C, B.card = 5) ∧ CorrelationOne C) ∧
      ∀ D : Family v, ((∀ B ∈ D, B.card = 5) ∧ CorrelationOne D) → D.card ≤ C.card := by
  simp only [IsOptimal, IsDifferenceCode, difference_injective_iff_correlation]

theorem optimal_of_bound {v : ℕ} [NeZero v] (C : Family v) (hC : IsDifferenceCode C)
    (hcard : C.card = (v-1)/20) : IsOptimal C := by
  refine ⟨hC, ?_⟩
  intro D hD
  rw [hcard]
  exact upper_bound D hD

theorem difference_image_eq {v : ℕ} (C : Family v) :
    (events C).image difference = C.biUnion (fun B => B.offDiag.image (fun p => p.1-p.2)) := by
  classical
  ext z
  simp only [Finset.mem_image, Finset.mem_biUnion, events]
  constructor
  · rintro ⟨⟨B,p⟩, hp, hz⟩
    obtain ⟨hB,hp⟩ := Finset.mem_sigma.mp hp
    exact ⟨B,hB,p,hp,hz⟩
  · rintro ⟨B,hB,p,hp,hz⟩
    exact ⟨⟨B,p⟩, Finset.mem_sigma.mpr ⟨hB,hp⟩, hz⟩

def code143 : Family 143 :=
  {{0,22,36,55,84}, {0,8,11,49,58}, {0,4,25,67,90}, {0,6,13,37,52},
   {0,1,17,83,109}, {0,2,12,56,125}, {0,5,32,75,103}}

def code144 : Family 144 :=
  {{0,16,21,35,41}, {0,49,99,102,136}, {0,7,9,33,69}, {0,4,31,44,83},
   {0,1,30,86,97}, {0,15,38,70,116}, {0,10,22,73,90}}

def code162 : Family 162 :=
  {{0,2,16,109,129}, {0,3,34,43,94}, {0,4,5,29,92}, {0,23,96,123,140},
   {0,32,78,90,108}, {0,11,48,112,154}, {0,41,79,126,136}, {0,7,13,28,110}}

def code167 : Family 167 :=
  {{0,29,132,134,150}, {0,73,79,118,131}, {0,59,155,156,163}, {0,15,34,72,82},
   {0,44,87,137,164}, {0,14,37,68,92}, {0,5,26,66,91}, {0,9,41,69,125}}

def code146 : Family 146 :=
  {{0,9,40,84,139},
   {0,23,27,33,143},
   {0,1,81,83,134},
   {0,17,89,94,118},
   {0,78,92,103,138},
   {0,42,61,76,98},
   {0,21,39,88,126}}

theorem code143_card : code143.card = 7 := by decide

theorem code143_weight : ∀ B ∈ code143, B.card = 5 := by
  intro B hB
  simp only [code143, Finset.mem_insert, Finset.mem_singleton] at hB
  rcases hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem code143_optimal : IsOptimal code143 ∧ code143.card = 7 := by
  refine ⟨optimal_of_bound code143 (is_code_of_card_image code143 code143_weight ?_) (by decide), code143_card⟩
  rw [difference_image_eq, events_card code143 code143_weight, code143_card]
  decide

theorem code144_card : code144.card = 7 := by decide

theorem code144_weight : ∀ B ∈ code144, B.card = 5 := by
  intro B hB
  simp only [code144, Finset.mem_insert, Finset.mem_singleton] at hB
  rcases hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem code144_optimal : IsOptimal code144 ∧ code144.card = 7 := by
  refine ⟨optimal_of_bound code144 (is_code_of_card_image code144 code144_weight ?_) (by decide), code144_card⟩
  rw [difference_image_eq, events_card code144 code144_weight, code144_card]
  decide

theorem code146_card : code146.card = 7 := by decide

theorem code146_weight : ∀ B ∈ code146, B.card = 5 := by
  intro B hB
  simp only [code146, Finset.mem_insert, Finset.mem_singleton] at hB
  rcases hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem code146_optimal : IsOptimal code146 ∧ code146.card = 7 := by
  refine ⟨optimal_of_bound code146 (is_code_of_card_image code146 code146_weight ?_) (by decide), code146_card⟩
  rw [difference_image_eq, events_card code146 code146_weight, code146_card]
  decide

theorem code162_card : code162.card = 8 := by decide

theorem code162_weight : ∀ B ∈ code162, B.card = 5 := by
  intro B hB
  simp only [code162, Finset.mem_insert, Finset.mem_singleton] at hB
  rcases hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem code162_optimal : IsOptimal code162 ∧ code162.card = 8 := by
  refine ⟨optimal_of_bound code162 (is_code_of_card_image code162 code162_weight ?_) (by decide), code162_card⟩
  rw [difference_image_eq, events_card code162 code162_weight, code162_card]
  decide

theorem code167_card : code167.card = 8 := by decide

theorem code167_weight : ∀ B ∈ code167, B.card = 5 := by
  intro B hB
  simp only [code167, Finset.mem_insert, Finset.mem_singleton] at hB
  rcases hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem code167_optimal : IsOptimal code167 ∧ code167.card = 8 := by
  refine ⟨optimal_of_bound code167 (is_code_of_card_image code167 code167_weight ?_) (by decide), code167_card⟩
  rw [difference_image_eq, events_card code167 code167_weight, code167_card]
  decide

end FiniteGeometry.OpticalCodes
