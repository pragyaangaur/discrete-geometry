import Mathlib.Tactic

/-! Arithmetic obstruction to the two alternatives in Source II.10, Theorem B. -/
namespace DiscreteGeometry.LowGap

def Represented (d : ℤ) : Prop :=
  ∃ u v w : ℤ, d = u^2 + 3*v^2 + 3*w^2

private theorem square_mod_three (u : ℤ) : u^2 % 3 = 0 ∨ u^2 % 3 = 1 := by
  rw [pow_two, Int.mul_emod]
  have h := Int.emod_nonneg u (by decide : (3:ℤ) ≠ 0)
  have k := Int.emod_lt_of_pos u (by decide : (0:ℤ) < 3)
  interval_cases u % 3 <;> decide

private theorem div_of_square (u : ℤ) (h : u^2 % 3 = 0) : 3 ∣ u := by
  rw [pow_two, Int.mul_emod] at h
  have k := Int.emod_nonneg u (by decide : (3:ℤ) ≠ 0)
  have j := Int.emod_lt_of_pos u (by decide : (0:ℤ) < 3)
  have t : u % 3 = 0 ∨ u % 3 = 1 ∨ u % 3 = 2 := by omega
  rcases t with e | e | e <;> rw [e] at h <;> norm_num at h <;> omega

theorem descend (d : ℤ) (h : Represented (9*d)) : Represented d := by
  obtain ⟨u,v,w,he⟩ := h
  obtain ⟨x,rfl⟩ := div_of_square u (by omega)
  have h3 : 3*d = 3*x^2 + v^2 + w^2 := by linarith
  have hv := square_mod_three v
  have hw := square_mod_three w
  obtain ⟨y,rfl⟩ := div_of_square v (by omega)
  obtain ⟨z,rfl⟩ := div_of_square w (by omega)
  exact ⟨x,y,z,by linarith⟩

theorem forbidden (k : ℕ) (m : ℤ) : ¬ Represented (9^k*(3*m+2)) := by
  induction k with
  | zero =>
    rintro ⟨u,v,w,he⟩
    norm_num at he
    have := square_mod_three u
    omega
  | succ k ih =>
    rw [pow_succ', mul_assoc]
    exact fun h => ih (descend _ h)

/-- Necessary arithmetic conditions for alternatives alpha and beta. -/
def Candidate (n h : ℤ) : Prop :=
  Represented ((h+1)^2 - 12*n + 3) ∨ 12*(n+1)-3 ≤ h^2

theorem obstruction (n h : ℤ) (k : ℕ) (m : ℤ)
    (hmax : h^2 < 12*(n+1)-3)
    (hd : (h+1)^2-12*n+3 = 9^k*(3*m+2)) : ¬ Candidate n h := by
  unfold Candidate
  rw [hd]
  exact not_or.mpr ⟨forbidden k m, not_le.mpr hmax⟩

def Gap (n h : ℤ) : Prop :=
  (h-1)^2 < 12*n-3 ∧ 12*n-3 ≤ h^2 ∧ Represented (h^2-12*n+3) ∧ ¬ Candidate n h

theorem first (t : ℤ) (ht : 0 ≤ t) :
    Gap (243*t^2+288*t+85) (54*t+32) := by
  refine ⟨by nlinarith, by nlinarith, ⟨1,1,1,by ring⟩, ?_⟩
  exact obstruction _ _ 1 (4*t+2) (by nlinarith) (by ring)

theorem second (t : ℤ) (ht : 0 ≤ t) :
    Gap (243*t^2+423*t+184) (54*t+47) := by
  refine ⟨by nlinarith, by nlinarith, ⟨2,0,0,by ring⟩, ?_⟩
  exact obstruction _ _ 1 (4*t+3) (by nlinarith) (by ring)

end DiscreteGeometry.LowGap
