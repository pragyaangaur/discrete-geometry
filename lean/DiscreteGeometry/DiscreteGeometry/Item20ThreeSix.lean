import Mathlib

/-! Scalar certificates for the three and three split of six spatial segments. -/
namespace DiscreteGeometry.ThreeSix

def a (v : ℝ) := (1+3*v)*(1+2*v)
def b (v : ℝ) := 1+v
def e (x y : ℝ) := (x+y)*(x^2+8*x*y+y^2)
def h (x y : ℝ) := 9*x^2*y^2*(x+y)^2
def Y (v : ℝ) :=
  (a v+b v)*((a v)^2+5*a v*b v+(b v)^2+(1+3*v)*(a v+b v))

lemma phase (v : ℝ) :
    Y v ^ 2 - e (a v) (b v) * Y v + h (a v) (b v) = 0 := by
  unfold Y e h a b
  ring

lemma dominance {v : ℝ} (hv : 0 ≤ v) :
    9 * e (a v) (b v) ≤ 10 * Y v := by
  have he : 10 * Y v - 9 * e (a v) (b v) =
      (a v+b v)*(36*v^4+108*v^3+36*v^2) := by
    unfold Y e a b
    ring
  apply sub_nonneg.mp
  rw [he]
  unfold a b
  positivity

lemma decreases {v w : ℝ} (hv : 0 ≤ v) (hw : v < w) :
    b w / a w < b v / a v := by
  have hp := hv.trans hw.le
  unfold a b
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  have hh : 0 < (w-v)*(4+6*(v+w)+6*v*w) := mul_pos (sub_pos.mpr hw) (by positivity)
  linarith

lemma tail {q : ℝ} (hq : 0 ≤ q) (hu : q ≤ 1) :
    3*(1+2*(q^3)^2-3*q^4) ≤ 4*(1-q^3)^2 := by
  have h1 := sub_nonneg.mpr hu
  have h2 : 0 ≤ (1-q)^3*(1+3*q+6*q^2+2*q^3) := by positivity
  linarith

lemma certificate {r u c p s : ℝ} (hr : 0 ≤ r) (hl : 3 ≤ 4*r^2)
    (hu : r^2 + 4*u^2 ≤ 1) (hc : 3*c^2 ≤ 4*(10/9-r^2))
    (hp : p^2+s^2 ≤ 1) :
    r*p+u*s+c*(1-p) ≤ 1 := by
  have h1 : r ≤ 1 := by nlinarith [sq_nonneg u]
  have h2 : 6/7 ≤ r := by nlinarith
  have h3 : c ≤ 39/56 := by nlinarith
  have h4 : 0 ≤ (1-r)*(3*(1+r)-8*c) :=
    mul_nonneg (by linarith) (by linarith)
  have h5 : (r-c)^2+u^2 ≤ (1-c)^2 := by linarith
  have h6 := mul_le_mul_of_nonneg_left hp (show 0 ≤ (r-c)^2+u^2 by positivity)
  have h7 : ((r-c)*p+u*s)^2 ≤ (1-c)^2 := by
    nlinarith only [h5,h6,sq_nonneg ((r-c)*s-u*p)]
  have h8 : (r-c)*p+u*s ≤ 1-c := by nlinarith
  linarith

lemma upper {z y m n : ℝ} (hy : y^2-m*y+n=0) (hm : m ≤ 2*y)
    (hz : z^2-m*z+n ≤ 0) : z ≤ y := by
  by_contra! h
  have hh := mul_pos (sub_pos.mpr h) (show 0 < z+y-m by linarith)
  linarith

lemma lower {z y m n : ℝ} (hy : y^2-m*y+n=0) (hm : m ≤ 2*z)
    (hz : 0 ≤ z^2-m*z+n) : y ≤ z := by
  by_contra! h
  have hh := mul_pos (sub_pos.mpr h) (show 0 < z+y-m by linarith)
  linarith

lemma digit_bound : (2:ℤ)*720*50000^6 < 2^128 := by norm_num

end DiscreteGeometry.ThreeSix
