import Mathlib.Tactic

/-! Arithmetic of the two-level hull construction and the shifted grids. -/
namespace DiscreteGeometry.Bridge

theorem prism_sum (a c h b t u : ℤ) :
    (b-t)*a*c + t*(a+h*(c-1)) +
        max 0 (t*((a-h)*(c-1)-h)-(b-t)*(h-u)) =
    a*b*c - min (t*(a-h)*(c-1)) ((h-u)*b+u*t) := by
  rcases le_total 0 (t*((a-h)*(c-1)-h)-(b-t)*(h-u)) with h₁ | h₁
  · rw [max_eq_right h₁, min_eq_right (by linarith)]
    ring
  · rw [max_eq_left h₁, min_eq_left (by linarith)]
    ring

theorem moving_branch (a b c h t : ℤ)
    (ht : 1 ≤ t) (hh : 1 ≤ h) (hb : 1 ≤ b)
    (hw : (h-1)*b+1 ≤ (a-h)*(c-1)) :
    3*h + min (t*(a-h)*(c-1)) ((h-1)*b+t) = h*(b+3)-(b-t) := by
  have hp := mul_nonneg (sub_nonneg.mpr ht) (mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ b by omega))
  rw [min_eq_right (by linarith [mul_le_mul_of_nonneg_left hw (show 0 ≤ t by omega)])]
  ring

theorem grid_loss (a b c k h B : ℤ) :
    (a+k+3)*(b+3)*(c-k+3)-h*(b+3)+B =
    (a+3)*(b+3)*(c+3)-(k*(k+a-c)+h)*(b+3)+B := by ring

theorem shift_five (L j B : ℤ) :
    L*(L+3)*(L+2)-15-(j+5*L+6)*L+(B+15) =
    L^3-j*L+B := by ring

theorem padding_window (L B : ℤ) (hl : 31 ≤ L) (hb : -3 ≤ B) (hm : B < 12) :
    12 ≤ B+15 ∧ B+15 ≤ L-4 := by omega

theorem third_residue (L m δ s v R : ℤ)
    (hl : 259 ≤ L) (hm : 1 ≤ m) (hm' : m ≤ 9)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (hs : 1 ≤ s) (hs' : s ≤ 3) (hv : 1 ≤ v) (hv' : v ≤ 3)
    (hr : 12 ≤ R) (hr' : R ≤ 27) :
    let j := m*(L+1)+δ+s-v
    let w := 6*m-3*δ-2*s+3*v+R
    4 ≤ w ∧ w < L+3 ∧
      j*L+s+R = (j-3*m)*(L+3)+w := by
  dsimp
  refine ⟨by omega, by omega, ?_⟩
  ring

end DiscreteGeometry.Bridge
