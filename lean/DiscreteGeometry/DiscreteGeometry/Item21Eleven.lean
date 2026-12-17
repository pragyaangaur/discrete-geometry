import Mathlib

/-! The strict support gap and circumdisk test for the four exceptional
noncontact paths of seven regular hendecagons, in circumradius units. -/
namespace DiscreteGeometry.Eleven
open Real

lemma half_bounds : 13/100 < sin (π/22) ∧ sin (π/22) < 1/7 := by
  have ha : 0 < π/22 := by positivity
  have hb : π/22 < 1/7 := by linarith [pi_lt_d4]
  refine ⟨?_, (sin_lt ha).trans hb⟩
  have h := sin_bound (show |π/22| ≤ 1 by rw [abs_of_pos ha]; linarith)
  rw [abs_of_pos ha] at h
  have hc := pow_le_pow_left₀ ha.le hb.le 3
  have hd := pow_le_pow_left₀ ha.le hb.le 5
  linarith [(abs_le.mp h).1, pi_gt_d4]

lemma support (t : ℝ) (hl : 13/100 < t) (hu : t < 1/7) :
    let c := 1 - 2*t^2
    1 + c < 2*(2*c^2-1) + 2*t ∧ 2*(2*c^2-1) + 2*t < 2 := by
  have ht : 0 < t := by linarith
  have h1 : 0 < 1-7*t+8*t^3 := by linarith [pow_pos ht 3]
  have hs : 1-(1/7:ℝ)^2 < 1-t^2 := by nlinarith
  have h2 : 0 < 8*t*(1-t^2)-1 := by
    nlinarith [mul_pos (sub_pos.mpr hl) (sub_pos.mpr hs)]
  dsimp
  constructor
  · linarith [mul_pos ht h1]
  · linarith [mul_pos ht h2]

theorem strict_clearance :
    1 + cos (π/11) < 2*cos (2*(π/11)) + 2*cos (5*π/11) ∧
      2*cos (2*(π/11)) + 2*cos (5*π/11) < 2 := by
  have he : cos (π/11) = 1 - 2*sin (π/22)^2 := by
    rw [show π/11 = 2*(π/22) by ring, cos_two_mul]
    linarith [sin_sq_add_cos_sq (π/22)]
  have hf : cos (5*π/11) = sin (π/22) := by
    rw [show 5*π/11 = π/2 - π/22 by ring, cos_pi_div_two_sub]
  rw [cos_two_mul, he, hf]
  exact support _ half_bounds.1 half_bounds.2

/-- Fold a cosine to the six possible absolute angle representatives. -/
def coeff (a b : ℕ) : ℤ :=
  let j := a % 22
  let u := min j (22-j)
  if u ≤ 5 then (if u = b then 1 else 0) else (if 11-u = b then -1 else 0)

def projection (dirs : List ℕ) (axis b : ℕ) : ℤ :=
  (dirs.map fun j => coeff (j+21-axis) b + coeff (j+23-axis) b).sum

def clear : List (List ℕ × ℕ) :=
  [([0,15,12,11,6,3],9), ([0,17,14,11,8,5],11),
   ([0,19,16,11,10,7],13), ([0,19,20,13,10,9],16)]

def touching : List (List ℕ × ℕ) :=
  [([0,17,14,9,8,5],9), ([0,17,14,13,8,5],13)]

theorem clear_coefficients : clear.all (fun p =>
    (List.range 6).map (projection p.1 p.2) == [0,0,2,0,0,2]) = true := by
  decide +kernel

theorem touch_coefficients : touching.all (fun p =>
    (List.range 6).map (projection p.1 p.2) == [1,1,0,0,0,0]) = true := by
  decide +kernel

end DiscreteGeometry.Eleven
