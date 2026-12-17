import Mathlib

namespace DiscreteGeometry.LongSeven

open Filter Topology

/-- The difference between the leading values cannot improve the smaller slope. -/
theorem slope (a b c d x : ℝ) (hab : a ≤ b) (hx : 0 < x)
    (h : b+x*d ≤ a+x*c) : d ≤ c := by
  apply (mul_le_mul_iff_right₀ hx).mp
  linarith

/-- A uniform comparison of two maxima of affine functions on a compact
space, using only strict separation of their slopes at leading maximizers. -/
theorem envelope {W P : Type*} [MetricSpace W] [MetricSpace P] [CompactSpace P]
    (a b c : W × P → ℝ) (ha : Continuous a)
    (hb : Continuous b) (hc : Continuous c)
    (w : ℕ → W) (p q : ℕ → P) (x : ℕ → ℝ) (v : W)
    (hw : Tendsto w atTop (𝓝 v)) (hx : Tendsto x atTop (𝓝 0))
    (hp : ∀ i, 0 < x i)
    (hq : ∀ i z, a (w i,z) ≤ a (w i,q i))
    (gap : ∀ y z, (∀ u, a (v,u) ≤ a (v,y)) →
      (∀ u, a (v,u) ≤ a (v,z)) → b (v,y) < c (v,z)) :
    ¬ (∀ i, a (w i,q i) + x i*c (w i,q i) ≤
      a (w i,p i) + x i*b (w i,p i)) := by
  intro bad
  obtain ⟨r, φ, hφ, ht⟩ := CompactSpace.tendsto_subseq (fun i => (p i,q i))
  have hf := hφ.tendsto_atTop
  have hy : Tendsto (fun i => (w (φ i),p (φ i))) atTop (𝓝 (v,r.1)) :=
    (hw.comp hf).prodMk_nhds (continuous_fst.continuousAt.tendsto.comp ht)
  have hz : Tendsto (fun i => (w (φ i),q (φ i))) atTop (𝓝 (v,r.2)) :=
    (hw.comp hf).prodMk_nhds (continuous_snd.continuousAt.tendsto.comp ht)
  have hmax : ∀ u, a (v,u) ≤ a (v,r.2) := by
    intro u
    have hu : Tendsto (fun i => (w (φ i),u)) atTop (𝓝 (v,u)) :=
      (hw.comp hf).prodMk_nhds tendsto_const_nhds
    exact le_of_tendsto_of_tendsto (ha.continuousAt.tendsto.comp hu)
      (ha.continuousAt.tendsto.comp hz) (Eventually.of_forall (fun i => hq (φ i) u))
  have h1 := (ha.continuousAt.tendsto.comp hz).add
    ((hx.comp hf).mul (hc.continuousAt.tendsto.comp hz))
  have h2 := (ha.continuousAt.tendsto.comp hy).add
    ((hx.comp hf).mul (hb.continuousAt.tendsto.comp hy))
  have he := le_of_tendsto_of_tendsto h1 h2
    (Eventually.of_forall (fun i => (bad (φ i))))
  simp only [zero_mul, add_zero] at he
  have hlt := gap r.1 r.2 (fun u => (hmax u).trans he) hmax
  have hle : c (v,r.2) ≤ b (v,r.1) :=
    le_of_tendsto_of_tendsto (hc.continuousAt.tendsto.comp hz)
      (hb.continuousAt.tendsto.comp hy) (Eventually.of_forall (fun i =>
        (slope _ _ _ _ _ (hq (φ i) (p (φ i))) (hp (φ i)) (bad (φ i)))))
  exact hlt.not_ge hle

theorem cubic_lower (d g f : ℝ) (hd : 0 < d) (hg : 15*g ≤ d^2) (hf : 0 ≤ f) :
    (9*d/10)^3-d*(9*d/10)^2+g*(9*d/10)-f < 0 := by
  nlinarith [mul_le_mul_of_nonneg_right hg hd.le, pow_pos hd 3]

theorem pole (d Y Z W : ℝ)
    (h : (9*d/10-Y)*(9*d/10-Z)*(9*d/10-W) < 0)
    (hz : Z ≤ Y) (hw : W ≤ Y) : 9*d/10 < Y := by
  by_contra! hn
  exact h.not_ge (mul_nonneg (mul_nonneg (sub_nonneg.mpr hn)
    (sub_nonneg.mpr (hz.trans hn))) (sub_nonneg.mpr (hw.trans hn)))

theorem reduce (y d g f a b c q p : ℝ)
    (h : y^3=d*y^2-g*y+f) :
    a*y^4+b*y^3+c*y^2+q*y+p =
      (a*(d^2-g)+b*d+c)*y^2+(a*(f-d*g)-b*g+q)*y+((a*d+b)*f+p) := by
  linear_combination (a*(y+d)+b)*h

theorem interpolate (r q p d y : ℝ) (hd : 0 < d)
    (hl : 9*d/10 ≤ y) (hu : y ≤ d)
    (ha : 0 < 81*d^2*r+90*d*q+100*p)
    (hb : 0 < 90*d^2*r+95*d*q+100*p)
    (hc : 0 < 100*d^2*r+100*d*q+100*p) :
    0 < r*y^2+q*y+p := by
  have hx : 0 ≤ 10*d-10*y := by linarith
  have hz : 0 ≤ 10*y-9*d := by linarith
  have e : 100*d^2*(r*y^2+q*y+p) =
      (10*d-10*y)^2*(81*d^2*r+90*d*q+100*p) +
      2*(10*d-10*y)*(10*y-9*d)*(90*d^2*r+95*d*q+100*p) +
      (10*y-9*d)^2*(100*d^2*r+100*d*q+100*p) := by ring
  apply (mul_pos_iff_of_pos_left (show 0 < 100*d^2 by positivity)).mp
  rw [e]
  rcases hx.eq_or_lt with h | h
  · have : 0 < 10*y-9*d := by linarith
    positivity
  · positivity

theorem slope_gap (a b d : ℝ) (hd : 0 < d) (h : 0 < d*(a-b)) : b < a :=
  sub_pos.mp ((mul_pos_iff_of_pos_left hd).mp h)

end DiscreteGeometry.LongSeven
