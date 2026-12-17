import DiscreteGeometry.Item39C

/-!
# Item 39: Theorem C for `n ≤ 40`, counted up to all symmetries

The twelve symmetries of the hexagonal lattice that fix the cell `(0, 0)` are generated, in axial
coordinates, by the rotation `(a, b) ↦ (−b, a + b)` and the reflection `(a, b) ↦ (b, a)`. Two
sets of cells are equivalent (`Equiv`) when one is the image of the other under one of these
twelve maps followed by a translation.

`minimisers_sym_count` proves that for `1 ≤ n ≤ 40` the minimisers in normal form (see
`Item39C.lean`) fall into exactly as many equivalence classes as the entry of Source's table
`symTab`, which `Item39.source_table` identifies with `G(D₀)`. Every minimiser is a translate of one
in normal form, so these are also the classes of all minimisers. The proof moves the symmetries
to the parameters of the hexagons: the image of a hexagon with bounds `(m₁, M₁, m₂, M₂, m₃, M₃)`
under a symmetry is again a hexagon, with permuted and negated bounds. The orbits on the finite
set of parameters are then checked by kernel reduction (`check1` to `check5`) against a list of representatives.
-/

namespace DiscreteGeometry.Item39S

open DiscreteGeometry.Item25 DiscreteGeometry.Item39C Polyhex

/-- Six bounds `(m₁, M₁, m₂, M₂, m₃, M₃)`. -/
abbrev Bnd := ℤ × ℤ × ℤ × ℤ × ℤ × ℤ

/-- The hexagon with given bounds. -/
def hexB (b : Bnd) : Finset Cell := hexSet b.1 b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2.1 b.2.2.2.2.2

/-- The rotation of the lattice by one sixth of a turn. -/
def rotC (c : Cell) : Cell := (-c.2, c.1 + c.2)

/-- The reflection of the lattice in the line `c₁ = c₂`. -/
def reflC (c : Cell) : Cell := (c.2, c.1)

def rotB (b : Bnd) : Bnd := (-b.2.2.2.1, -b.2.2.1, b.2.2.2.2.1, b.2.2.2.2.2, b.1, b.2.1)

def reflB (b : Bnd) : Bnd := (b.2.2.1, b.2.2.2.1, b.1, b.2.1, b.2.2.2.2.1, b.2.2.2.2.2)

/-- The symmetry `rot^k ∘ refl^e`. -/
def gC (k : ℕ) (e : Bool) (c : Cell) : Cell := rotC^[k] (if e then reflC c else c)

def gB (k : ℕ) (e : Bool) (b : Bnd) : Bnd := rotB^[k] (if e then reflB b else b)

lemma image_rot (b : Bnd) : (hexB b).image rotC = hexB (rotB b) := by
  obtain ⟨m1, M1, m2, M2, m3, M3⟩ := b
  ext ⟨u, v⟩
  simp only [hexB, rotB, rotC, Finset.mem_image, mem_hexSet, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨a, b, h, rfl, rfl⟩; omega
  · intro h; exact ⟨u + v, -u, by omega, by ring, by ring⟩

lemma image_refl (b : Bnd) : (hexB b).image reflC = hexB (reflB b) := by
  obtain ⟨m1, M1, m2, M2, m3, M3⟩ := b
  ext ⟨u, v⟩
  simp only [hexB, reflB, reflC, Finset.mem_image, mem_hexSet, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨a, b, h, rfl, rfl⟩; omega
  · intro h; exact ⟨v, u, by omega, rfl, rfl⟩

lemma image_g (k : ℕ) (e : Bool) (b : Bnd) : (hexB b).image (gC k e) = hexB (gB k e b) := by
  have h0 : (hexB b).image (fun c => if e then reflC c else c) =
      hexB (if e then reflB b else b) := by
    cases e
    · simp
    · simpa using image_refl b
  induction k with
  | zero =>
    have : gC 0 e = fun c => if e then reflC c else c := rfl
    rw [this, h0]; rfl
  | succ k ih =>
    have : gC (k + 1) e = rotC ∘ gC k e := by
      funext c; simp only [gC, Function.comp_apply, Function.iterate_succ_apply']
    rw [this, ← Finset.image_image, ih, image_rot]
    simp only [gB, Function.iterate_succ_apply']

/-- The parameters of a hexagon in normal form. -/
def toB (p : ℤ × ℤ × ℤ × ℤ) : Bnd := (0, p.1 - p.2.1, 0, p.1 - p.2.2.1, p.2.2.2, p.1)

/-- The parameters `(s, x, y, z)` of the translate of a hexagon into normal form. -/
def normB (b : Bnd) : ℤ × ℤ × ℤ × ℤ :=
  (b.2.2.2.2.2 - b.1 - b.2.2.1, b.2.2.2.2.2 - b.2.1 - b.2.2.1, b.2.2.2.2.2 - b.1 - b.2.2.2.1,
    b.2.2.2.2.1 - b.1 - b.2.2.1)

lemma hexOf_normB (b : Bnd) : hexOf (normB b) = (hexB b).image (· + (-b.1, -b.2.2.1)) := by
  obtain ⟨m1, M1, m2, M2, m3, M3⟩ := b
  ext ⟨u, v⟩
  simp only [hexOf, hexB, normB, Finset.mem_image, mem_hexSet, Prod.exists, Prod.mk_add_mk,
    Prod.mk.injEq]
  constructor
  · intro h; exact ⟨u + m1, v + m2, by omega, by ring, by ring⟩
  · rintro ⟨a, b, h, rfl, rfl⟩; omega

lemma hexOf_toB (p : ℤ × ℤ × ℤ × ℤ) : hexB (toB p) = hexOf p := rfl

/-- The action of the symmetry `(k, e)` on parameters in normal form. -/
def act (k : ℕ) (e : Bool) (p : ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ × ℤ := normB (gB k e (toB p))

lemma hexOf_act (k : ℕ) (e : Bool) (p : ℤ × ℤ × ℤ × ℤ) :
    ∃ t : Cell, hexOf (act k e p) = ((hexOf p).image (gC k e)).image (· + t) := by
  refine ⟨(-(gB k e (toB p)).1, -(gB k e (toB p)).2.2.1), ?_⟩
  rw [act, hexOf_normB, ← hexOf_toB, image_g]

/-- Two sets of cells are equivalent when a symmetry of the lattice followed by a translation
maps one onto the other. -/
def Equiv (S T : Finset Cell) : Prop :=
  ∃ k : Fin 6, ∃ e : Bool, ∃ t : Cell, T = (S.image (gC k e)).image (· + t)

/-- Representatives of the classes, `n = 1, …, 40`. -/
def repTab : List (List (ℤ × ℤ × ℤ × ℤ)) := [[(0, 0, 0, 0)], [(1, 0, 0, 1)], [(1, 0, 0, 0)], [(2, 0, 1, 1)], [(2, 0, 0, 1)], [(2, 0, 0, 0), (3, 0, 1, 2)], [(3, 1, 1, 1)], [(3, 0, 1, 1)], [(3, 0, 0, 1), (4, 0, 2, 2)], [(4, 1, 1, 2)], [(4, 0, 1, 2)], [(4, 1, 1, 1)], [(4, 0, 1, 1), (5, 1, 1, 3)], [(5, 1, 2, 2)], [(5, 0, 2, 2)], [(5, 1, 1, 2)], [(5, 0, 1, 2)], [(5, 1, 1, 1), (6, 1, 2, 3)], [(6, 2, 2, 2)], [(6, 1, 1, 3)], [(6, 1, 2, 2)], [(6, 0, 2, 2), (7, 1, 2, 4)], [(6, 1, 1, 2), (7, 1, 3, 3)], [(7, 2, 2, 3)], [(6, 1, 1, 1)], [(7, 1, 2, 3)], [(7, 2, 2, 2)], [(7, 1, 1, 3), (8, 1, 3, 4)], [(7, 1, 2, 2), (8, 2, 2, 4)], [(8, 2, 3, 3)], [(7, 1, 1, 2), (8, 1, 2, 4)], [(8, 1, 3, 3)], [(8, 2, 2, 3)], [(9, 1, 4, 4), (9, 2, 2, 5)], [(8, 1, 2, 3)], [(8, 2, 2, 2), (9, 2, 3, 4)], [(9, 3, 3, 3)], [(8, 1, 2, 2), (9, 1, 3, 4)], [(9, 2, 2, 4)], [(9, 2, 3, 3)]]

def reps (n : ℕ) : Finset (ℤ × ℤ × ℤ × ℤ) := (repTab.getD (n - 1) []).toFinset

/-- The finite check of the orbits (kernel reduction). -/
lemma check1 : ∀ n < 41, 1 ≤ n → (reps n).card = Item39.symTab.getD (n - 1) 0 := by
  decide +kernel

lemma check2 : ∀ n < 41, 1 ≤ n → ∀ r ∈ reps n, r ∈ params n := by
  decide +kernel

lemma check3 : ∀ n < 41, 1 ≤ n →
    ∀ p ∈ params n, ∀ k : Fin 6, ∀ e : Bool, act k e p ∈ params n := by
  decide +kernel

lemma check4 : ∀ n < 41, 1 ≤ n → ∀ p ∈ params n, ∃ k : Fin 6, ∃ e : Bool, act k e p ∈ reps n := by
  decide +kernel

/-- Distinct representatives lie in distinct orbits. -/
def SepOK (n : ℕ) : Prop :=
  ∀ r ∈ reps n, ∀ r' ∈ reps n, ∀ k : Fin 6, ∀ e : Bool, act k e r ≠ r' ∨ r = r'

instance (n : ℕ) : Decidable (SepOK n) := by unfold SepOK; infer_instance

lemma check5 : ∀ n < 41, 1 ≤ n → SepOK n := by
  decide +kernel

lemma lo_add (A : Finset Cell) (hA : A.Nonempty) (u : Cell) (f : Cell → ℤ)
    (hf : ∀ c, f (c + u) = f c + f u - f 0) :
    lo (A.image (· + u)) f = lo A f + f u - f 0 := by
  obtain ⟨c, hc, ec⟩ := exists_lo hA f
  obtain ⟨d, hd, ed⟩ := exists_lo (hA.image (· + u)) f
  obtain ⟨d', hd', rfl⟩ := Finset.mem_image.mp hd
  have h1 := lo_le (Finset.mem_image_of_mem (· + u) hc) f
  have h2 := lo_le hd' f
  rw [hf] at h1 ed
  omega

/-- Translating a hexagon in normal form to another one in normal form is the identity. -/
lemma translate_normal {p q : ℤ × ℤ × ℤ × ℤ} {n : ℕ} (hp : p ∈ params n) (hq : q ∈ params n)
    {u : Cell} (h : hexOf q = (hexOf p).image (· + u)) : p = q := by
  have tp := good_tight (mem_params.mp hp).2.2.2
  have tq := good_tight (mem_params.mp hq).2.2.2
  have h1 := lo_add (hexOf p) tp.1 u Prod.fst (fun c => by simp)
  have h2 := lo_add (hexOf p) tp.1 u Prod.snd (fun c => by simp)
  rw [← h, tq.2.1, tp.2.1] at h1
  rw [← h, tq.2.2.2.1, tp.2.2.2.1] at h2
  simp only [Prod.fst_zero, Prod.snd_zero] at h1 h2
  have hu : u = 0 := Prod.ext (by simp; omega) (by simp; omega)
  subst hu
  have : hexOf q = hexOf p := by rw [h]; simp
  exact hexOf_injOn n hp hq this.symm

/-- **Theorem C for `n ≤ 40`, up to all symmetries.** For `1 ≤ n ≤ 40` there is a set `L` of
minimisers in normal form, of size the entry of Source's table `symTab`, whose members are pairwise
inequivalent, and every minimiser in normal form is equivalent to a member of `L`. -/
theorem minimisers_sym_count (n : ℕ) (h1 : 1 ≤ n) (h40 : n ≤ 40) :
    ∃ L : Finset (Finset Cell), L.card = Item39.symTab.getD (n - 1) 0 ∧
      (∀ T ∈ L, T ∈ Minimisers n) ∧ (∀ T ∈ L, ∀ T' ∈ L, Equiv T T' → T = T') ∧
      ∀ S ∈ Minimisers n, ∃ T ∈ L, Equiv S T := by
  have hcard := check1 n (by omega) h1
  have hsub : reps n ⊆ params n := check2 n (by omega) h1
  have hclosed := check3 n (by omega) h1
  have hcover := check4 n (by omega) h1
  have hsep := check5 n (by omega) h1
  have hinj : Set.InjOn hexOf (reps n) := (hexOf_injOn n).mono (by exact_mod_cast hsub)
  refine ⟨(reps n).image hexOf, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn hinj, hcard]
  · intro T hT
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hT
    rw [minimisers_eq]
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (hsub hr))
  · intro T hT T' hT' ⟨k, e, t, hk⟩
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hT
    obtain ⟨r', hr', rfl⟩ := Finset.mem_image.mp hT'
    obtain ⟨t0, h0⟩ := hexOf_act k e r
    have hmem := hclosed r (hsub hr) k e
    have : hexOf r' = (hexOf (act k e r)).image (· + (t - t0)) := by
      rw [hk, h0]
      conv_rhs => rw [Finset.image_image]
      congr 1
      funext c; simp only [Function.comp_apply]; abel
    have := translate_normal hmem (hsub hr') this
    rcases hsep r hr r' hr' k e with h | h
    · exact absurd this h
    · rw [h]
  · intro S hS
    have hS' : S ∈ ((params n).image hexOf : Set (Finset Cell)) := by rw [← minimisers_eq]; exact hS
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hS')
    obtain ⟨k, e, hk⟩ := hcover p hp
    obtain ⟨t, ht⟩ := hexOf_act k e p
    exact ⟨hexOf (act k e p), Finset.mem_image_of_mem _ hk, k, e, t, ht⟩

end DiscreteGeometry.Item39S
