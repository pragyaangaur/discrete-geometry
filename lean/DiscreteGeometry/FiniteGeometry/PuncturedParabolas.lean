import Mathlib

namespace FiniteGeometry.PuncturedParabolas

variable {F : Type*} [Field F]

/-- A normalized quadratic equation has a root exactly when its completed square does. -/
theorem quadratic_root_iff (a b c : F) (ha : a ≠ 0) :
    (∃ t : F, a * t^2 + 2*b*t + c = 0) ↔ IsSquare (b^2 - a*c) := by
  rw [isSquare_iff_exists_sq]
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨a*t+b, ?_⟩
    linear_combination -a * ht
  · rintro ⟨s, hs⟩
    refine ⟨(s-b)/a, ?_⟩
    apply (mul_left_cancel₀ (pow_ne_zero 2 ha))
    field_simp
    linear_combination -hs

/-- The reciprocal-coefficient discriminant of three punctured parabolas. -/
theorem reciprocal_discriminant (u v w : F)
    (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) :
    (1/v)^2 - (1/u+1/v)*(1/v+1/w) = -(u+v+w)/(u*v*w) := by
  field_simp
  ring

/-- Existence of a zero-sum triple of points with the indicated reciprocal
coefficients, in the case where every pairwise coefficient sum is nonzero. -/
theorem zero_sum_iff_square (u v w : F)
    (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (huv : u+v ≠ 0) (huw : u+w ≠ 0) (hvw : v+w ≠ 0) :
    (∃ x y z : F, x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧
      x+y+z = 0 ∧ x^2/u+y^2/v+z^2/w = 0) ↔
      IsSquare (-(u+v+w)/(u*v*w)) := by
  have A : 1/u+1/v ≠ 0 := by
    intro h
    apply huv
    field_simp at h
    linear_combination h
  have H := quadratic_root_iff (1/u+1/v) (1/v) (1/v+1/w) A
  rw [reciprocal_discriminant u v w hu hv hw] at H
  rw [← H]
  constructor
  · rintro ⟨x,y,z,hx,hy,hz,hxyz,hq⟩
    refine ⟨x/z, ?_⟩
    have hy' : y = -x-z := by linear_combination hxyz
    rw [hy'] at hq
    field_simp
    field_simp at hq
    linear_combination hq
  · rintro ⟨t,ht⟩
    have ht₀ : t ≠ 0 := by
      intro h
      subst t
      simp at ht
      apply hvw
      field_simp at ht
      linear_combination ht
    have ht₁ : -1-t ≠ 0 := by
      intro h
      have h' : t = -1 := by linear_combination -h
      rw [h'] at ht
      apply huw
      field_simp at ht
      have hp : v*(u+w) = 0 := by linear_combination ht
      exact (mul_eq_zero.mp hp).resolve_left hv
    refine ⟨t,-1-t,1,ht₀,ht₁,one_ne_zero,by ring,?_⟩
    field_simp at ht ⊢
    linear_combination ht


/-- A family is a cap when every zero-sum triple of its points is constant. -/
def IsCap (B : Set F) : Prop :=
  ∀ u ∈ B, ∀ v ∈ B, ∀ w ∈ B, ∀ x y z : F,
    x ≠ 0 → y ≠ 0 → z ≠ 0 → x+y+z = 0 →
    x^2/u+y^2/v+z^2/w = 0 → x = y ∧ y = z ∧ u = v ∧ v = w

theorem constant_coefficients (h3 : (3 : F) = 0) (u x y z : F)
    (hu : u ≠ 0) (hxyz : x+y+z = 0)
    (hq : x^2/u+y^2/u+z^2/u = 0) : x = y ∧ y = z := by
  field_simp at hq
  have hz : z = -x-y := by linear_combination hxyz
  rw [hz] at hq
  have hs : (x-y)^2 = 0 := by
    linear_combination -hq + (x^2+y^2)*h3
  have hxy : x = y := sub_eq_zero.mp (by simpa [pow_two] using hs)
  constructor
  · exact hxy
  · linear_combination -hxyz + hxy + y*h3

/-- Exact discriminant criterion for the entire family, including repeated
coefficients. In characteristic three, constant triples are automatically safe. -/
theorem cap_iff (h3 : (3 : F) = 0) (B : Set F)
    (hn : ∀ b ∈ B, b ≠ 0) (hp : ∀ u ∈ B, ∀ v ∈ B, u+v ≠ 0) :
    IsCap B ↔ ∀ u ∈ B, ∀ v ∈ B, ∀ w ∈ B,
      ¬(u=v ∧ v=w) → ¬IsSquare (-(u+v+w)/(u*v*w)) := by
  constructor
  · intro H u hu v hv w hw hnc hs
    obtain ⟨x,y,z,hx,hy,hz,hxyz,hq⟩ :=
      (zero_sum_iff_square u v w (hn u hu) (hn v hv) (hn w hw)
        (hp u hu v hv) (hp u hu w hw) (hp v hv w hw)).mpr hs
    exact hnc (H u hu v hv w hw x y z hx hy hz hxyz hq).2.2
  · intro H u hu v hv w hw x y z hx hy hz hxyz hq
    by_cases hc : u=v ∧ v=w
    · obtain ⟨rfl,rfl⟩ := hc
      obtain ⟨hxy,hyz⟩ := constant_coefficients h3 u x y z (hn u hu) hxyz hq
      exact ⟨hxy,hyz,rfl,rfl⟩
    · exact False.elim (H u hu v hv w hw hc
        ((zero_sum_iff_square u v w (hn u hu) (hn v hv) (hn w hw)
          (hp u hu v hv) (hp u hu w hw) (hp v hv w hw)).mp
          ⟨x,y,z,hx,hy,hz,hxyz,hq⟩))

end FiniteGeometry.PuncturedParabolas
