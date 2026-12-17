import Mathlib.Tactic
/-! Determinant certificates for the sliding three-arm polycube. -/
namespace DiscreteGeometry.TopBand

def triple (p q r : Fin 3 → ℝ) :=
  p 0*(q 1*r 2-q 2*r 1) + p 1*(q 2*r 0-q 0*r 2) + p 2*(q 0*r 1-q 1*r 0)

def points (A C T B : ℝ) : Fin 7 → Fin 3 → ℝ :=
  ![![0,0,0],![1,0,0],![1,-B,0],![1,-B,-(C+1)],![0,T,0],![0,0,1],![-(A+1),0,1]]

def slack (p : Fin 7 → Fin 3 → ℝ) (i j k r : Fin 7) :=
  -triple (p j-p i) (p k-p i) (p r-p i)

variable (A C T B : ℝ)

set_option maxHeartbeats 600000 in
theorem support_123 (_hA : 0 ≤ A) (_hC : 0 ≤ C) (_hT : 0 ≤ T) (_hB : 0 ≤ B)
    (r : Fin 7) : 0 ≤ slack (points A C T B) 1 2 3 r := by
  have he : slack (points A C T B) 1 2 3 r = ![B + C*B, 0, 0, 0, B + C*B, B + C*B, B + B + A*B + C*B + C*B + A*C*B] r := by
    fin_cases r <;> norm_num [slack,points,triple] <;> ring <;> simp
  rw [he]
  fin_cases r <;> simp <;> positivity

set_option maxHeartbeats 600000 in
theorem support_152 (_hA : 0 ≤ A) (_hC : 0 ≤ C) (_hT : 0 ≤ T) (_hB : 0 ≤ B)
    (r : Fin 7) : 0 ≤ slack (points A C T B) 1 5 2 r := by
  have he : slack (points A C T B) 1 5 2 r = ![B, 0, 0, B + C*B, B, 0, B + A*B] r := by
    fin_cases r <;> norm_num [slack,points,triple] <;> ring <;> simp
  rw [he]
  fin_cases r <;> simp <;> positivity

set_option maxHeartbeats 600000 in
theorem support_134 (_hA : 0 ≤ A) (_hC : 0 ≤ C) (_hT : 0 ≤ T) (_hB : 0 ≤ B)
    (r : Fin 7) : 0 ≤ slack (points A C T B) 1 3 4 r := by
  have he : slack (points A C T B) 1 3 4 r = ![T + C*T, 0, B + C*B, 0, 0, T + C*T + B, T + T + A*T + C*T + C*T + A*C*T + B] r := by
    fin_cases r <;> norm_num [slack,points,triple] <;> ring <;> simp
  rw [he]
  fin_cases r <;> simp <;> positivity

set_option maxHeartbeats 600000 in
theorem support_145 (_hA : 0 ≤ A) (_hC : 0 ≤ C) (_hT : 0 ≤ T) (_hB : 0 ≤ B)
    (r : Fin 7) : 0 ≤ slack (points A C T B) 1 4 5 r := by
  have he : slack (points A C T B) 1 4 5 r = ![T, 0, B, T + C*T + B, 0, 0, T + A*T] r := by
    fin_cases r <;> norm_num [slack,points,triple] <;> ring <;> simp
  rw [he]
  fin_cases r <;> simp <;> positivity

set_option maxHeartbeats 600000 in
theorem support_263 (_hA : 0 ≤ A) (_hC : 0 ≤ C) (_hT : 0 ≤ T) (_hB : 0 ≤ B)
    (r : Fin 7) : 0 ≤ slack (points A C T B) 2 6 3 r := by
  have he : slack (points A C T B) 2 6 3 r = ![B + A*B + C*B + A*C*B, B + B + A*B + C*B + C*B + A*C*B, 0, 0, T + T + A*T + C*T + C*T + A*C*T + B + A*B + C*B + A*C*B, B + A*B + C*B + A*C*B, 0] r := by
    fin_cases r <;> norm_num [slack,points,triple] <;> ring <;> simp
  rw [he]
  fin_cases r <;> simp <;> positivity

set_option maxHeartbeats 600000 in
theorem support_256 (_hA : 0 ≤ A) (_hC : 0 ≤ C) (_hT : 0 ≤ T) (_hB : 0 ≤ B)
    (r : Fin 7) : 0 ≤ slack (points A C T B) 2 5 6 r := by
  have he : slack (points A C T B) 2 5 6 r = ![B + A*B, B + A*B, 0, B + A*B + C*B + A*C*B, T + A*T + B + A*B, 0, 0] r := by
    fin_cases r <;> norm_num [slack,points,triple] <;> ring <;> simp
  rw [he]
  fin_cases r <;> simp <;> positivity

set_option maxHeartbeats 600000 in
theorem support_364 (_hA : 0 ≤ A) (_hC : 0 ≤ C) (_hT : 0 ≤ T) (_hB : 0 ≤ B)
    (r : Fin 7) : 0 ≤ slack (points A C T B) 3 6 4 r := by
  have he : slack (points A C T B) 3 6 4 r = ![A*T + C*T + A*C*T, T + T + A*T + C*T + C*T + A*C*T + B, T + T + A*T + C*T + C*T + A*C*T + B + A*B + C*B + A*C*B, 0, 0, T + T + A*T + A*T + C*T + A*C*T + B + A*B, 0] r := by
    fin_cases r <;> norm_num [slack,points,triple] <;> ring <;> simp
  rw [he]
  fin_cases r <;> simp <;> positivity

set_option maxHeartbeats 600000 in
theorem support_465 (_hA : 0 ≤ A) (_hC : 0 ≤ C) (_hT : 0 ≤ T) (_hB : 0 ≤ B)
    (r : Fin 7) : 0 ≤ slack (points A C T B) 4 6 5 r := by
  have he : slack (points A C T B) 4 6 5 r = ![T + A*T, T + A*T, T + A*T + B + A*B, T + T + A*T + A*T + C*T + A*C*T + B + A*B, 0, 0, 0] r := by
    fin_cases r <;> norm_num [slack,points,triple] <;> ring <;> simp
  rw [he]
  fin_cases r <;> simp <;> positivity

set_option maxHeartbeats 800000 in
theorem determinant_sum :
    let p := points A C T B
    triple (p 1) (p 2) (p 3) +
    triple (p 1) (p 5) (p 2) +
    triple (p 1) (p 3) (p 4) +
    triple (p 1) (p 4) (p 5) +
    triple (p 2) (p 6) (p 3) +
    triple (p 2) (p 5) (p 6) +
    triple (p 3) (p 6) (p 4) +
    triple (p 4) (p 6) (p 5) =
    (A+2)*(B+T)*(C+2)-T := by
  norm_num [points,triple]
  ring

end DiscreteGeometry.TopBand
