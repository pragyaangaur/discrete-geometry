import Mathlib.Tactic

/-! The leaf-count bound from the one-colour estimate and leaf recursion of Source.
The three classes are permuted so that the first type of the first colour repeats. -/
namespace DiscreteGeometry.Leaves

def cost (x : ℤ) := (max (x-1) 0) * (max (x-2) 0)

theorem linear (x : ℤ) : 2*(x-2) ≤ cost x := by
  unfold cost
  by_cases h : x ≤ 2
  · rw [max_eq_right (by omega : x-2 ≤ 0)]
    simp
    omega
  · rw [max_eq_left (by omega : 0 ≤ x-1), max_eq_left (by omega : 0 ≤ x-2)]
    nlinarith

theorem quadratic (x : ℤ) (hx : 4 ≤ x) : 4*x-12 ≤ cost x := by
  unfold cost
  rw [max_eq_left (by omega : 0 ≤ x-1), max_eq_left (by omega : 0 ≤ x-2)]
  nlinarith

theorem mono (x y z R : ℤ) (h : cost x + cost y + cost z ≤ 2*R) :
    x+y+z-6 ≤ R := by
  linarith [linear x, linear y, linear z]

theorem single_class (x u R : ℤ) (h : 0 ≤ R) (hx : cost x ≤ 2*R)
    (hu : cost u ≤ 2*R) : x+u-6 ≤ R := by
  by_cases e : 4 ≤ x
  · by_cases g : u ≤ x
    · linarith [quadratic x e]
    · linarith [quadratic u (by omega)]
  · by_cases g : 4 ≤ u
    · linarith [quadratic u g]
    · omega

/-- Each leaf's cost in a smallest counterexample must be nonpositive. -/
theorem local_bound (R R' N N' b d slack delta : ℤ)
    (hc : R < N-6) (hi : N'-6 ≤ R') (hl : N ≤ N'+1)
    (hs : 0 ≤ slack) (he : R-R' = slack+d-b+1-delta) :
    d+1-delta ≤ b := by omega

def Charge (x b d : ℤ) : Prop :=
  (0 < x → d ≤ b) ∧ (2 ≤ x → d+1 ≤ b)

theorem count (x y z u v w a b c d e R : ℤ)
    (hx : 2 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hs : a+b+c = d+e)
    (h1 : Charge x a d) (h2 : Charge y b d) (h3 : Charge z c d)
    (h4 : Charge u a e) (h5 : Charge v b e) (h6 : Charge w c e)
    (hp : cost x + cost y + cost z ≤ 2*R)
    (hq : cost u + cost v + cost w ≤ 2*R) (hr : 0 ≤ R) :
    x+y+z+u+v+w-6 ≤ R := by
  unfold Charge at *
  have av := h1.2 hx
  have zv : v = 0 := by by_contra! g; have := h5.1 (by omega); omega
  have zw : w = 0 := by by_contra! g; have := h6.1 (by omega); omega
  subst v; subst w
  by_cases g : u = 0
  · linarith [mono x y z R hp]
  by_cases k : 2 ≤ u
  · have eu := h4.2 k
    have ey : y = 0 := by by_contra! f; have := h2.1 (by omega); omega
    have ez : z = 0 := by by_contra! f; have := h3.1 (by omega); omega
    subst y; subst z
    simp only [show cost 0 = 0 by decide, add_zero] at hp hq
    have t := single_class x u R hr hp hq
    omega
  · have eu := h4.1 (by omega)
    have ly : y ≤ 1 := by by_contra! f; have := h2.2 (by omega); omega
    have lz : z ≤ 1 := by by_contra! f; have := h3.2 (by omega); omega
    have py : 0 ≤ cost y := by unfold cost; positivity
    have pz : 0 ≤ cost z := by unfold cost; positivity
    linarith [linear x]

end DiscreteGeometry.Leaves
