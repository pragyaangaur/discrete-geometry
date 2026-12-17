import Mathlib.Tactic

/-! Arithmetic used in the run enumeration for polycube excess. -/
namespace DiscreteGeometry.Runs

theorem average_band (A N H M d D : ℤ) (hh : 1 ≤ H) (hd : 0 ≤ d) (hdD : d ≤ D)
    (variation : |H*A-(2*N+D)| ≤ H*(M-3*D)) :
    |H*A-2*N| ≤ H*M-(3*H-1)*d := by
  rw [abs_le] at variation ⊢
  have h := mul_nonneg (show 0 ≤ 3*H-1 by omega) (show 0 ≤ D-d by omega)
  constructor <;> linarith

theorem suffix_band (A rem H B d D : ℤ) (hh : 1 ≤ H) (hd : 0 ≤ d) (hdD : d ≤ D)
    (variation : |H*A-(2*rem+D)| ≤ H*(B-3*D)) :
    H*(A-B+2*d) ≤ 2*rem ∧ 2*rem ≤ H*(A+B-3*d) := by
  have hband := average_band A rem H B d D hh hd hdD variation
  rw [abs_le] at hband variation
  have h := mul_nonneg (show 0 ≤ H-1 by omega) hd
  have h' := mul_nonneg (show 0 ≤ H by omega) (show 0 ≤ D-d by omega)
  constructor <;> linarith

/-- Twice the integral gained by dropping one point of a broken line is
the oriented triangle expression tested by the upper hull scan. -/
theorem envelope_step (x y z a b c : ℤ)
    (slope : (b-a)*(z-y) ≤ (c-b)*(y-x)) :
    (a+b)*(y-x)+(b+c)*(z-y) ≤ (a+c)*(z-x) := by
  linarith

/-- Monotonicity after widening an interpolated section by a unit square. -/
theorem section_gain (S T x y u v : ℝ) (h : S ≤ T) :
    (u-x)+(v-y) ≤ (T+u+v+1)-(S+x+y+1) := by
  linarith

end DiscreteGeometry.Runs
