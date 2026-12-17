import Mathlib

namespace DiscreteGeometry.LongSide

theorem benchmark (N A E : ℝ) (hN : 16 ≤ N)
    (he : E ≤ 0.000029*(N+1)^2)
    (ha : N+0.318*(N+1)^2-0.28 ≤ E+A+2*N) : 0.294*N^2 ≤ A := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hN) (show 0 ≤ N by linarith)]

theorem degree (N A d : ℝ) (hN : 0 < N)
    (ha : 0.294*N^2 ≤ A) (hu : A ≤ 0.637*d*N) : 0.45*N ≤ d := by
  apply le_of_mul_le_mul_right _ hN
  nlinarith

theorem triangle (N : ℝ) (h : 16 ≤ N) :
    0.28868*N^2+1.7321*N+0.04*((0.8*N)^3/(N+1))
      ≤ N+0.318*(N+1)^2-0.28 := by
  have he : (0.8*N)^3/(N+1) ≤ 0.512*N^2 := by
    rw [div_le_iff₀ (by linarith : 0 < N+1)]
    nlinarith [sq_nonneg N]
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ N by linarith)]

theorem heavy (N m : ℝ) (h : 16 ≤ N) (hm : 0.8*N ≤ m) :
    m*(N-m)+(N-m)^2/4+2*N+0.04*N^2 ≤ N+0.318*(N+1)^2-0.28 := by
  nlinarith [sq_nonneg (m-0.8*N), mul_nonneg (show 0 ≤ N by linarith)
    (sub_nonneg.mpr hm), mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ N by linarith)]

theorem multiplicity (N m : ℝ) (hn : 16 ≤ N) (h : m ≤ 1 ∨ 2 ≤ m)
    (he : 0.04*m*(m^2-1) ≤ 0.000029*(N+1)^3) : m ≤ 0.106*N := by
  rcases h with h|h
  · linarith
  by_contra! hf
  have hp := pow_le_pow_left₀ (by linarith : 0 ≤ 0.099*(N+1))
    (show 0.099*(N+1) ≤ m by linarith) 3
  have h3 := mul_nonneg (show 0 ≤ m by linarith) (show 0 ≤ m^2-4 by nlinarith)
  nlinarith [show 0 < (N+1)^3 from pow_pos (by linarith) 3]

theorem split (N d r m E : ℝ) (hn : 16 ≤ N) (hd : 0.45*N ≤ d)
    (hr : 1 ≤ r) (hm : m ≤ 0.106*N)
    (hh : 0.318*(2*d*r+2*r)-0.28 ≤ E+r+2*m*r)
    (he : E ≤ 0.000029*(N+1)^2) : r ≤ 0.002*N := by
  by_contra! hf
  have hx : 0.033*N*r ≤ E := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hd) (show 0 ≤ r by linarith),
      mul_nonneg (sub_nonneg.mpr hm) (show 0 ≤ r by linarith),
      mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ r by linarith)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ N by linarith),
    mul_nonneg (show 0 ≤ N by linarith) (sub_nonneg.mpr hf.le)]

theorem base (N p L : ℝ) (h : 0 < N) (hp : 0 ≤ p)
    (hi : 6.28*0.294*N^2 ≤ p^2) (hu : p ≤ L+1.002*N) : 0.35*N ≤ L := by
  by_contra! hf
  nlinarith [mul_pos (show 0 < 1.352*N-p by linarith)
    (show 0 < 1.352*N+p by linarith)]

theorem extension (N L m r : ℝ) (hr : 1 ≤ r) (hu : r ≤ 0.002*N)
    (hl : 0.35*N ≤ L) (hm : m ≤ 0.106*N) :
    2*(m+r)+2+0.001*N < 0.99*L := by linarith

theorem clear (d : ℝ) (h : 1 ≤ d) : 1.01 < 1+d^2-0.008*d := by nlinarith

end DiscreteGeometry.LongSide
