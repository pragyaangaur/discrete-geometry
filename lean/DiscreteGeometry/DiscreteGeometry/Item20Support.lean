import Mathlib

namespace DiscreteGeometry.Support

theorem angular (s c a x h e : ℝ) :
    a*(e-((s-c)^2+x^2-c^2))+ (a-h)*(x^2-c^2) =
    a*(e-(s-c)^2)-h*(x^2-c^2) := by ring

theorem decreasing (s t u v : ℝ) (hs : 0 < s) (ht : s < t)
    (hu : u < s) (h : s*v ≤ t*u) : v-u < t-s := by
  apply lt_of_mul_lt_mul_left _ hs.le
  nlinarith [mul_pos (sub_pos.mpr ht) (sub_pos.mpr hu)]

theorem strictTail (s t u v a : ℝ) (hs : 0 < s) (ht : s < t)
    (hu : u < s) (h : s*v ≤ t*u) (ha : 0 < a) :
    -2*a*(t-v) < -2*a*(s-u) := by
  have k := decreasing s t u v hs ht hu h
  nlinarith [mul_pos ha (show 0 < t-v-(s-u) by linarith)]

theorem productTail (s t a b p q : ℝ) (hs : 0 < s) (ht : s<t)
    (hp : p < 0) (hq : q < p) (h : b ≤ a) : b+t*q < a+s*p := by
  nlinarith [mul_lt_mul_of_pos_left hq (show 0 < t by linarith),
    mul_lt_mul_of_neg_right ht hp]

theorem growth (s c F a : ℝ) (hs : 0 < s) (h : s ≤ c) (ha : 0 < a)
    (hf : 0 < F) : 0 < F+s*(-2*a*(s-c)) := by
  have hh : 0 ≤ 2*s*a*(c-s) := by
    have : 0 ≤ c-s := by linarith
    positivity
  linarith

theorem change (x y z d : ℝ) :
    (x+d)*(y+z)-x*y=x*z+y*d+d*z := by ring

theorem rotational (h k a b : ℝ) (hh : 0 < h) (hk : 0 < k) :
    (a-b+2*h*k) > (a-b-2*h*k) := by nlinarith

theorem covariance (p q k : ℝ) (hk : 0 ≤ k) :
    (p-q)*((-k*p)-(-k*q)) ≤ 0 := by
  nlinarith [mul_nonneg hk (sq_nonneg (p-q))]

theorem mixture {ι : Type*} [Fintype ι] (p w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) :
    (∑ i, w i*p i)^2 ≤ ∑ i, w i*(p i)^2 := by
  let m := ∑ i, w i*p i
  have h : 0 ≤ ∑ i, w i*(p i-m)^2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
  have eq : ∑ i, w i*(p i-m)^2 =
      (∑ i, w i*(p i)^2) - (∑ i, w i*p i)*(2*m) + (∑ i, w i)*m^2 := by
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [eq,hs] at h
  unfold m at h
  linarith

theorem domination (h f d v : ℝ) (hh : |h|+d ≤ v)
    (hf : |f| ≤ |h|) : |f|+d ≤ v := by linarith

theorem infinity (a b f g : ℝ) (h : a ≤ b) :
    |f|+a-(|g|+b) ≤ |f|-|g| := by linarith

end DiscreteGeometry.Support
