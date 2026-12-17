import Mathlib

/-!
# Item 12: the convex path for four segments in R^3

For segments `s₁, s₂, s₃, s₄` the path `0, s₁, s₁+s₂, s₁+s₂+s₃, s₁+s₂+s₃+s₄`
is split into the three simplices `{p₀,p₁,p₂,p₃}`, `{p₀,p₁,p₃,p₄}`,
`{p₁,p₂,p₃,p₄}`. The theorem `path_triangulation` says that the three
simplex determinants add up to the sum of the four ordered minors, which is
`3!` times Gori's bound. The theorem `path_minors_pos` says that the five
determinants of the point configuration (each one omits a point) are
positive when the four ordered minors are, which is what makes the three
simplices a triangulation of the hull.
-/

namespace DiscreteGeometry

open Matrix

/-- The determinant of the matrix with rows `u, v, w`. -/
noncomputable def det3 (u v w : Fin 3 → ℝ) : ℝ := Matrix.det (Matrix.of ![u, v, w])

lemma det3_eq (u v w : Fin 3 → ℝ) :
    det3 u v w = u 0 * (v 1 * w 2 - v 2 * w 1) - u 1 * (v 0 * w 2 - v 2 * w 0)
      + u 2 * (v 0 * w 1 - v 1 * w 0) := by
  simp [det3, Matrix.det_fin_three]
  ring

theorem path_triangulation (s₁ s₂ s₃ s₄ : Fin 3 → ℝ) :
    det3 s₁ (s₁ + s₂) (s₁ + s₂ + s₃) + det3 s₁ (s₁ + s₂ + s₃) (s₁ + s₂ + s₃ + s₄)
      + det3 s₂ (s₂ + s₃) (s₂ + s₃ + s₄)
      = det3 s₁ s₂ s₃ + det3 s₁ s₂ s₄ + det3 s₁ s₃ s₄ + det3 s₂ s₃ s₄ := by
  simp only [det3_eq, Pi.add_apply]
  ring

theorem path_minors_pos (s₁ s₂ s₃ s₄ : Fin 3 → ℝ)
    (h123 : 0 < det3 s₁ s₂ s₃) (h124 : 0 < det3 s₁ s₂ s₄)
    (h134 : 0 < det3 s₁ s₃ s₄) (h234 : 0 < det3 s₂ s₃ s₄) :
    -- omit p₀, p₁, p₂, p₃, p₄ in turn (differences taken from the first point kept)
    0 < det3 s₂ (s₂ + s₃) (s₂ + s₃ + s₄) ∧
    0 < det3 (s₁ + s₂) (s₁ + s₂ + s₃) (s₁ + s₂ + s₃ + s₄) ∧
    0 < det3 s₁ (s₁ + s₂ + s₃) (s₁ + s₂ + s₃ + s₄) ∧
    0 < det3 s₁ (s₁ + s₂) (s₁ + s₂ + s₃ + s₄) ∧
    0 < det3 s₁ (s₁ + s₂) (s₁ + s₂ + s₃) := by
  have e1 : det3 s₂ (s₂ + s₃) (s₂ + s₃ + s₄) = det3 s₂ s₃ s₄ := by
    simp only [det3_eq, Pi.add_apply]; ring
  have e2 : det3 (s₁ + s₂) (s₁ + s₂ + s₃) (s₁ + s₂ + s₃ + s₄)
      = det3 s₁ s₃ s₄ + det3 s₂ s₃ s₄ := by
    simp only [det3_eq, Pi.add_apply]; ring
  have e3 : det3 s₁ (s₁ + s₂ + s₃) (s₁ + s₂ + s₃ + s₄)
      = det3 s₁ s₂ s₄ + det3 s₁ s₃ s₄ := by
    simp only [det3_eq, Pi.add_apply]; ring
  have e4 : det3 s₁ (s₁ + s₂) (s₁ + s₂ + s₃ + s₄)
      = det3 s₁ s₂ s₃ + det3 s₁ s₂ s₄ := by
    simp only [det3_eq, Pi.add_apply]; ring
  have e5 : det3 s₁ (s₁ + s₂) (s₁ + s₂ + s₃) = det3 s₁ s₂ s₃ := by
    simp only [det3_eq, Pi.add_apply]; ring
  rw [e1, e2, e3, e4, e5]
  exact ⟨h234, by linarith, by linarith, by linarith, h123⟩

end DiscreteGeometry
