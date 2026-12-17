import Mathlib
namespace DiscreteGeometry.RowScale

theorem budget (d : ℕ) (u : ℝ) :
    (u^d+u)*(u^(d-1)+1) =
    u^d*u^(d-1)+u^d+u*u^(d-1)+u := by ring

theorem area (c Y J L Q a b : ℝ) :
    (2*c*L+a*Q)*(J*Y+b)-2*c*L*J*Y =
    2*c*L*b+a*Q*J*Y+a*Q*b := by ring

theorem taper {f H j C : ℝ} (h : f ≤ C+j*H/2) (hj : 0 ≤ j) (hH : 0 ≤ H) :
    -C ≤ j*H-f := by nlinarith

theorem power_identity (d : ℕ) (w J : ℝ) :
    (w*J)^(d+1)=w^d*(w*J^(d+1)) := by rw [mul_pow,pow_succ w];ring

theorem accumulation (d : ℕ) (w J T A B : ℝ)
    (hw : 0 ≤ w) (hj : 0 ≤ J) (hwT : w ≤ A*T)
    (hJ : w*J^(d+1) ≤ B*T^(d+1)) :
    (w*J)^(d+1) ≤ A^d*B*T^(2*d+1) := by
  rw [power_identity]
  calc
    _ ≤ (A*T)^d*(B*T^(d+1)) :=
      mul_le_mul (pow_le_pow_left₀ hw hwT d) hJ (by positivity)
        (pow_nonneg (hw.trans hwT) d)
    _ = _ := by rw [mul_pow,show 2*d+1=d+(d+1) by omega,pow_add];ring

theorem combine_bounds {d : ℕ} (n T K : ℝ) (hn : 0 ≤ n) (ht : 0 < T)
    (hk : 0 ≤ K) (h : n^(d+1) ≤ K*T^(2*d+1)) :
    n^((d+1:ℝ)/(2*d+1)) ≤ K^(1/(2*(d:ℝ)+1))*T := by
  have he : (0:ℝ) < 2*d+1 := by positivity
  have h' := Real.rpow_le_rpow (by positivity) h (show 0 ≤ 1/(2*(d:ℝ)+1) by positivity)
  rw [Real.mul_rpow hk (by positivity), ← Real.rpow_natCast_mul hn,
    ← Real.rpow_natCast_mul ht.le] at h'
  push_cast at h'
  rw [mul_one_div, mul_one_div, div_self he.ne', Real.rpow_one] at h'
  exact h'

end DiscreteGeometry.RowScale
