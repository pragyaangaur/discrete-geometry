import Mathlib

/-! Triangle pair budgets and angular constraints for k = 5 mod 6. -/
namespace DiscreteGeometry.FiveExact

theorem room (m j I W : ℝ) (he : W - I = m + 6*j) :
    W - 2*(1+j) = (m-2)+I+4*j := by linarith

theorem short_cost (j W : ℝ) (hj : 1 ≤ j) (he : W=1+6*j) :
    3 ≤ W - 2*(1+j) := by linarith

theorem extreme_limit {m a b W : ℝ} (ha : a ≤ 2) (hb : b ≤ 2)
    (hw : 0 ≤ W) (he : a+b-W=6-m)
    (hn : m=2 → b=0) (hi : m=3 → a*b=0)
    (hm : m=2 ∨ m=3 ∨ 4 ≤ m) : 4 ≤ m := by
  rcases hm with h|h|h
  · linarith [hn h]
  · rcases mul_eq_zero.mp (hi h) with h0|h0 <;> linarith
  · exact h

theorem shared_short {W I : ℝ} (hw : 0 ≤ W) (hi : I=1+1) :
    I-W ≠ 6-3 := by linarith

theorem forbidden_phase (t p : ℝ) :
    (2*p-2)*(t/6)+t=(4+2*p)*(t/6) := by ring

theorem angular_loss {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : w ≤ 1) :
    0 ≤ 2 - 2*w + u + v := by linarith

theorem height {g c A B : ℝ} (hc : 0 ≤ c) (h : g ≤ B)
    (ha : A = c*B) : c*g ≤ A := by
  rw [ha]; exact mul_le_mul_of_nonneg_left h hc

theorem short_margin {D : ℝ} (hp : 0 < D) (hd : D^2=3/4) :
    D/4 < 1/(4*D) := by
  apply (lt_div_iff₀ (by positivity : 0 < 4*D)).mpr
  nlinarith

theorem charge_removal {w i u T e : ℝ} (hi : 0 ≤ i) (hu : 0 ≤ u)
    (h : w+i+u=2*T) (he : 2-e ≤ w) : 1-e/2 ≤ T := by linarith

theorem number_uncovered (n p r : ℤ) (h : n-2-r ≤ p) :
    6*n-6*p ≤ 6*(2+r) := by omega

theorem linear_saving (n p z A D t : ℝ) (h : n=p+z) :
    p*A + z*D + 2*z*t/12 = n*A - z*(A-D-t/6) := by rw [h];ring

theorem phase_grid (j : ℤ) (h : 0 < 6*j) (h' : 6*j < 12) : j=1 := by omega

theorem endpoint_slots (a b w : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a+b=2) (he : w=a ∨ w=b) : w ≤ 2 := by
  rcases he with hi|hi <;> linarith

theorem residual_area (p n D t Q w err : ℝ)
    (ht : 0 ≤ t) (hw : 2*(n-p) - err ≤ w) :
    n*Q-(n-p)*(Q-D-t/6)-t*err/12 ≤
      p*Q+(n-p)*D+t*w/12 := by
  nlinarith [mul_le_mul_of_nonneg_left hw ht]

end DiscreteGeometry.FiveExact
