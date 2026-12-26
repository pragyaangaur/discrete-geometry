import Mathlib.FieldTheory.Finite.Extension
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic

namespace FiniteGeometry.RegularQGraphs

open Module
variable {K L : Type*} [Field K] [Field L] [Algebra K L]

abbrev U (K : Type*) := Fin 3 → K
abbrev W (K : Type*) := Fin 4 → K
abbrev V (K : Type*) := U K × W K

/-- A q-graph represented by its subspace-valued closed neighbourhoods on
nonzero representative vectors. Symmetry enforces independence of a
projective point's choice of representative. -/
def RegularFamily (N : V K → Submodule K (V K)) (d : ℕ) : Prop :=
  ∀ x : V K, x ≠ 0 → x ∈ N x ∧ finrank K (N x) = d ∧
    ∀ y : V K, y ≠ 0 → (y ∈ N x ↔ x ∈ N y)

theorem representative_invariance {N : V K → Submodule K (V K)} {d : ℕ}
    (h : RegularFamily N d) {x : V K} (hx : x ≠ 0)
    (a : K) (ha : a ≠ 0) : N (a • x) = N x := by
  have hax : a • x ≠ 0 := smul_ne_zero ha hx
  ext y
  by_cases hy : y = 0
  · simp [hy]
  · rw [(h _ hax).2.2 _ hy, (h _ hx).2.2 _ hy]
    constructor
    · intro hh
      have hh' := (N y).smul_mem a⁻¹ hh
      simpa [smul_smul,ha] using hh'
    · intro hh
      exact (N y).smul_mem a hh

/-- A pair of adjacent representatives generates a whole clique, as
required when graph edges are the two-dimensional projective lines. -/
theorem adjacent_span_clique {N : V K → Submodule K (V K)} {d : ℕ}
    (h : RegularFamily N d) {x y : V K} (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : y ∈ N x) (z w : V K) (hz : z ≠ 0)
    (hzspan : z ∈ Submodule.span K ({x,y} : Set (V K)))
    (hwspan : w ∈ Submodule.span K ({x,y} : Set (V K))) :
    w ∈ N z := by
  have hxx := (h x hx).1
  have hyy := (h y hy).1
  have hyx := ((h x hx).2.2 y hy).mp hxy
  have hspanx : Submodule.span K ({x,y} : Set (V K)) ≤ N x :=
    Submodule.span_le.mpr (by
      intro a ha
      rcases (show a=x ∨ a=y from by simpa using ha) with rfl | rfl
      · exact hxx
      · exact hxy)
  have hspany : Submodule.span K ({x,y} : Set (V K)) ≤ N y :=
    Submodule.span_le.mpr (by
      intro a ha
      rcases (show a=x ∨ a=y from by simpa using ha) with rfl | rfl
      · exact hyx
      · exact hyy)
  have hxz := ((h x hx).2.2 z hz).mp (hspanx hzspan)
  have hyz := ((h y hy).2.2 z hz).mp (hspany hzspan)
  exact (Submodule.span_le.mpr (by
    intro a ha
    rcases (show a=x ∨ a=y from by simpa using ha) with rfl | rfl
    · exact hxz
    · exact hyz)) hwspan

theorem ambient_rank : finrank K (V K) = 7 := by simp [V,U,W]

/-- Standard alternating symplectic form on the four-dimensional residual space. -/
def symp (x y : W K) : K :=
  x 0*y 1-x 1*y 0+x 2*y 3-x 3*y 2

def sympLinear (x : W K) : W K →ₗ[K] K where
  toFun := symp x
  map_add' y z := by simp [symp]; ring
  map_smul' a y := by simp [symp]; ring

theorem symp_self (x : W K) : symp x x = 0 := by
  unfold symp
  ring

theorem symp_swap (x y : W K) : symp x y = -symp y x := by
  unfold symp
  ring

theorem symp_surjective (x : W K) (hx : x ≠ 0) :
    Function.Surjective (sympLinear x) := by
  intro c
  have hne : ∃ i : Fin 4, x i ≠ 0 := by
    by_contra! h
    apply hx
    funext i
    exact h i
  obtain ⟨i,hi⟩ := hne
  fin_cases i
  · refine ⟨![0,c/x 0,0,0],?_⟩
    change symp x _ = c
    simp [symp]
    field_simp [show x 0 ≠ 0 from hi]
  · refine ⟨![-(c/x 1),0,0,0],?_⟩
    change symp x _ = c
    simp [symp]
    field_simp [show x 1 ≠ 0 from hi]
  · refine ⟨![0,0,0,c/x 2],?_⟩
    change symp x _ = c
    simp [symp]
    field_simp [show x 2 ≠ 0 from hi]
  · refine ⟨![0,0,-(c/x 3),0],?_⟩
    change symp x _ = c
    simp [symp]
    field_simp [show x 3 ≠ 0 from hi]

theorem symp_ker_rank (x : W K) (hx : x ≠ 0) :
    finrank K (LinearMap.ker (sympLinear x)) = 3 := by
  have h := LinearMap.finrank_range_add_finrank_ker (sympLinear x)
  rw [LinearMap.range_eq_top.mpr (symp_surjective x hx),finrank_top,Module.finrank_self] at h
  simp at h
  omega

/-- A graph of multiplication by c on the three-dimensional subspace. -/
noncomputable def graphMap (e : W K ≃ₗ[K] L) (i : U K →ₗ[K] L) (c : L) :
    U K →ₗ[K] V K :=
  (LinearMap.id : U K →ₗ[K] U K).prod
    (e.symm.toLinearMap.comp ((LinearMap.mulLeft K c).comp i))

noncomputable def graph (e : W K ≃ₗ[K] L) (i : U K →ₗ[K] L) (c : L) :
    Submodule K (V K) := LinearMap.range (graphMap e i c)

theorem mem_graph (e : W K ≃ₗ[K] L) (i : U K →ₗ[K] L) (c : L)
    (y : V K) : y ∈ graph e i c ↔ e y.2 = c*i y.1 := by
  constructor
  · rintro ⟨z,hz⟩
    have h1 := congrArg Prod.fst hz
    have h2 := congrArg Prod.snd hz
    simp [graphMap] at h1 h2
    rw [← h2, e.apply_symm_apply,h1]
  · intro h
    refine ⟨y.1,?_⟩
    apply Prod.ext
    · rfl
    · apply e.injective
      simpa [graphMap] using h.symm

theorem graph_rank (e : W K ≃ₗ[K] L) (i : U K →ₗ[K] L) (c : L) :
    finrank K (graph e i c) = 3 := by
  rw [graph,LinearMap.finrank_range_of_inj]
  · simp
  · intro x y h
    exact congrArg Prod.fst h

/-- Lift the symplectic kernel into the residual four-space in V. -/
def verticalMap (x : W K) : LinearMap.ker (sympLinear x) →ₗ[K] V K :=
  (LinearMap.inr K (U K) (W K)).comp (LinearMap.ker (sympLinear x)).subtype

def vertical (x : W K) : Submodule K (V K) := LinearMap.range (verticalMap x)

theorem mem_vertical (x : W K) (y : V K) :
    y ∈ vertical x ↔ y.1=0 ∧ symp x y.2=0 := by
  constructor
  · rintro ⟨z,hz⟩
    have h1 := congrArg Prod.fst hz
    have h2 := congrArg Prod.snd hz
    simp [verticalMap] at h1 h2
    exact ⟨h1.symm, h2 ▸ (show symp x z.val=0 from z.property)⟩
  · rintro ⟨h1,h2⟩
    refine ⟨⟨y.2,h2⟩,?_⟩
    apply Prod.ext
    · exact h1.symm
    · rfl

theorem vertical_rank (x : W K) (hx : x ≠ 0) :
    finrank K (vertical x) = 3 := by
  rw [vertical,LinearMap.finrank_range_of_inj]
  · exact symp_ker_rank x hx
  · intro a b h
    apply Subtype.ext
    exact congrArg Prod.snd h

/-- The piecewise neighbourhood family of the source construction. -/
noncomputable def neighbourhood (e : W K ≃ₗ[K] L) (i : U K →ₗ[K] L)
    (x : V K) : Submodule K (V K) := by
  classical
  exact if x.1=0 then vertical x.2 else graph e i (e x.2 / i x.1)

theorem regular_neighbourhood (e : W K ≃ₗ[K] L) (i : U K →ₗ[K] L)
    (hi : Function.Injective i) : RegularFamily (neighbourhood e i) 3 := by
  classical
  have hnon (x : V K) (hx : x ≠ 0) (h : x.1=0) : x.2≠0 := by
    intro he; apply hx; exact Prod.ext h he
  have hden (x : V K) (h : x.1≠0) : i x.1≠0 := by
    intro he; apply h; apply hi; simpa using he
  intro x hx
  by_cases hx1 : x.1=0
  · have hx2 := hnon x hx hx1
    refine ⟨?_,?_,?_⟩
    · simp [neighbourhood,hx1,mem_vertical,symp_self]
    · have he : neighbourhood e i x = vertical x.2 := by simp [neighbourhood,hx1]
      rw [he]
      exact vertical_rank x.2 hx2
    · intro y hy
      by_cases hy1 : y.1=0
      · simp [neighbourhood,hx1,hy1,mem_vertical,symp_swap x.2 y.2]
      · simp [neighbourhood,hx1,hy1,mem_vertical,mem_graph]
        intro h
        exact hx2 (e.injective (by simpa using h))
  · have hxden := hden x hx1
    refine ⟨?_,?_,?_⟩
    · simp [neighbourhood,hx1,mem_graph,hxden]
    · have he : neighbourhood e i x = graph e i (e x.2 / i x.1) := by simp [neighbourhood,hx1]
      rw [he]
      exact graph_rank e i _
    · intro y hy
      by_cases hy1 : y.1=0
      · have hy2 := hnon y hy hy1
        simp [neighbourhood,hx1,hy1,mem_vertical,mem_graph]
        intro h
        exact hy2 (e.injective (by simpa using h))
      · have hyden := hden y hy1
        simp only [neighbourhood,hx1,hy1,ite_false,mem_graph]
        constructor <;> intro h <;> field_simp [hxden,hyden] at h ⊢ <;> linear_combination -h

/-- Embed a three-dimensional coordinate space into a four-dimensional one. -/
def pad : U K →ₗ[K] W K where
  toFun x j := if h : j.val<3 then x ⟨j.val,h⟩ else 0
  map_add' x y := by
    funext j
    by_cases h : j.val<3 <;> simp [h]
  map_smul' a x := by
    funext j
    by_cases h : j.val<3 <;> simp [h]

theorem pad_injective : Function.Injective (pad (K:=K)) := by
  intro x y h
  funext j
  have hh := congrFun h (Fin.castLE (by decide : 3≤4) j)
  simpa [pad,Fin.castLE] using hh

/-- The actual general existence theorem for every finite field. -/
theorem regular_seven_two (K : Type*) [Field K] [Finite K] :
    ∃ N : V K → Submodule K (V K), RegularFamily N 3 := by
  classical
  obtain ⟨p,hp⟩ := CharP.exists K
  letI : CharP K p := hp
  letI : Fact p.Prime := ⟨CharP.char_is_prime K p⟩
  let L := FiniteField.Extension K p 4
  let e : W K ≃ₗ[K] L := LinearEquiv.ofFinrankEq _ _
    (by simp [L,FiniteField.finrank_extension])
  let i : U K →ₗ[K] L := e.toLinearMap.comp pad
  exact ⟨neighbourhood e i, regular_neighbourhood e i (e.injective.comp pad_injective)⟩

end FiniteGeometry.RegularQGraphs
