import Mathlib

namespace DiscreteGeometry.NoReverse

theorem halfspace (k w t : ℝ) (hw : 0 < w)
    (h : k^2-2*w*k*t+w^2 ≤ k^2) : w ≤ 2*k*t := by
  apply le_of_mul_le_mul_left _ hw
  nlinarith

theorem width (a b x y u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hx : x^2 ≤ a*u) (hy : x^2 ≤ b*v) (he : y=u+v)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    4*x^2 ≤ (a+b)*y := by
  have h : x^2*x^2 ≤ (a*v)*(b*u) := by
    calc
      _ ≤ (a*u)*(b*v) := mul_le_mul hx hy (sq_nonneg _) (mul_nonneg ha hu)
      _ = _ := by ring
  have h' : 2*x^2 ≤ a*v+b*u := by
    by_contra! hn
    nlinarith [sq_nonneg (a*v-b*u), mul_nonneg ha hv, mul_nonneg hb hu,
      mul_pos (sub_pos.mpr hn) (show 0 < 2*x^2+(a*v+b*u) by
        linarith [mul_nonneg ha hv, mul_nonneg hb hu])]
  rw [he]
  linarith

theorem reduce_force (k P s c d E : ℝ) (hk : 1/30 < k^2)
    (hp : P^2 ≤ s/3) (hs : 0 ≤ s) (he : 0 ≤ E)
    (hf : 4*k^2*c^2 ≤ P^2*s*E)
    (h : k^2=k^2*c^2+P^2*d^2) (hd : d^2 ≤ (1-s)/3) :
    (2/5)*c^2 ≤ s^2*E ∧ 1-c^2 ≤ 10*s*d^2 ∧
     1-10*s*(1-s)/3 ≤ c^2 := by
  have ht : 0 ≤ 1-c^2 := by
    apply nonneg_of_mul_nonneg_right _ (show 0 < k^2 by linarith)
    nlinarith [mul_nonneg (sq_nonneg P) (sq_nonneg d)]
  have hm : 1-c^2 ≤ 10*s*d^2 := by
    nlinarith [mul_le_mul_of_nonneg_right hp (sq_nonneg d),
      mul_le_mul_of_nonneg_right hk.le ht]
  refine ⟨?_,hm,?_⟩
  · nlinarith [mul_le_mul_of_nonneg_right hp (mul_nonneg hs he),
      mul_le_mul_of_nonneg_right hk.le (sq_nonneg c)]
  · nlinarith [mul_le_mul_of_nonneg_left hd hs]

noncomputable def gap (s t : ℝ) : ℝ :=
  (2/5-t*(1-s)*s^2/4)*(1-10*s*(1-s)/3)-s^2/3+t*s^2*(10*s*(1-s)/3)/10

theorem combine (s c d E t : ℝ) (_hs : 0 ≤ s) (hu : s ≤ 1)
    (ht : 0 ≤ t) (ht' : t ≤ 2) (hm : t*(1-s) ≤ 1)
    (he : E ≤ 1/3) (hb : (1-s)*(E-d*c)+d^2 ≤ (1-s)/3)
    (hf : 2/5*c^2 ≤ s^2*E) (hd : 1-c^2 ≤ 10*s*d^2)
    (hc : 1-10*s*(1-s)/3 ≤ c^2) : gap s t ≤ 0 := by
  have h₁ : E ≤ 1/3+t*(1-s)*c^2/4-t*s*d^2 := by
    nlinarith [mul_le_mul_of_nonneg_left hb ht,
      mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hm),
      mul_nonneg (mul_nonneg ht (sub_nonneg.mpr hu)) (sq_nonneg (d-c/2))]
  have h₂ : 0 ≤ 2/5-t*(1-s)*s^2/4-t*s^2/10 := by
    have v : (1-s)*s^2 ≤ 1/4 := by
      nlinarith [mul_le_mul_of_nonneg_left (show s^2 ≤ s by nlinarith)
        (sub_nonneg.mpr hu), sq_nonneg (s-1/2)]
    nlinarith [mul_le_mul ht' v (by positivity) (by norm_num),
      mul_le_mul ht' (show s^2 ≤ 1 by nlinarith) (sq_nonneg _) (by norm_num)]
  unfold gap
  nlinarith [mul_le_mul_of_nonneg_left h₁ (sq_nonneg s),
    mul_le_mul_of_nonneg_left hd (show 0 ≤ t*s^2 by positivity),
    mul_le_mul_of_nonneg_left hc h₂]

theorem early (s : ℝ) (ha : 1/3 ≤ s) (hb : s ≤ 1/2) : 0 < gap s (3/2) := by
  let x := 1/2-s
  have hx : 0 ≤ x := by unfold x; linarith
  have hy : x ≤ 1/6 := by unfold x; linarith
  have h : gap s (3/2) = x^4/8 + (3/4-5*x^2/4)*x^3 +
      7*x^2/8 + 43*x/192 + 13/1920 := by unfold gap x; ring
  rw [h]
  have hh : 0 ≤ 3/4-5*x^2/4 := by nlinarith
  positivity

theorem late (s : ℝ) (ha : 1/2 ≤ s) (hb : s ≤ 1) : 0 < gap s 2 := by
  let x := s-2/3
  have hx : -(1/6) ≤ x := by unfold x; linarith
  have hy : x ≤ 1/3 := by unfold x; linarith
  have h : gap s 2 = (5*x/3+14/9)*x^4 + (71/162-23*x/54)*x^2 +
      4*x/243 + 8/3645 := by unfold gap x; ring
  rw [h]
  nlinarith [mul_nonneg (show 0 ≤ 5*x/3+14/9 by linarith)
    (show 0 ≤ x^4 by positivity),
    mul_nonneg (sub_nonneg.mpr (show 1/4 ≤ 71/162-23*x/54 by linarith))
      (sq_nonneg x),sq_nonneg (x/2+4/243)]

theorem impossible (s c d E : ℝ) (hs : 0 ≤ s) (hu : s ≤ 1)
    (he : E ≤ 1/3) (hb : (1-s)*(E-d*c)+d^2 ≤ (1-s)/3)
    (hf : 2/5*c^2 ≤ s^2*E) (hd : 1-c^2 ≤ 10*s*d^2)
    (hc : 1-10*s*(1-s)/3 ≤ c^2) : False := by
  have hl : 1/3 ≤ s := by
    by_contra! h
    nlinarith [mul_le_mul_of_nonneg_left he (sq_nonneg s)]
  rcases le_total s (1/2) with hm|hm
  · exact (early s hl hm).not_ge (combine s c d E (3/2) hs hu (by norm_num)
      (by norm_num) (by linarith) he hb hf hd hc)
  · exact (late s hm hu).not_ge (combine s c d E 2 hs hu (by norm_num)
      (by norm_num) (by linarith) he hb hf hd hc)

end DiscreteGeometry.NoReverse
