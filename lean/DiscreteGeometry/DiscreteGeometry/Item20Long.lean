import Mathlib

namespace DiscreteGeometry.LongSix

open Filter Topology

/-- The difference between the leading values cannot improve the smaller slope. -/
theorem slope (a b c d x : ℝ) (hab : a ≤ b) (hx : 0 < x)
    (h : b+x*d < a+x*c) : d < c := by
  apply (mul_lt_mul_iff_right₀ hx).mp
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
    ¬ (∀ i, a (w i,q i) + x i*c (w i,q i) <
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
    (Eventually.of_forall (fun i => (bad (φ i)).le))
  simp only [zero_mul, add_zero] at he
  have hlt := gap r.1 r.2 (fun u => (hmax u).trans he) hmax
  have hle : c (v,r.2) ≤ b (v,r.1) :=
    le_of_tendsto_of_tendsto (hc.continuousAt.tendsto.comp hz)
      (hb.continuousAt.tendsto.comp hy) (Eventually.of_forall (fun i =>
        (slope _ _ _ _ _ (hq (φ i) (p (φ i))) (hp (φ i)) (bad (φ i))).le))
  exact hlt.not_ge hle

theorem prismoid (A B M u v w : ℝ)
    (hp : 2*A ≤ u) (hq : 2*B ≤ v) (hm : 2*M ≤ w)
    (he : u+v+w ≤ 2*(A+B+M)) :
    2*A=u ∧ 2*B=v ∧ 2*M=w := by
  constructor
  · linarith
  · constructor <;> linarith

theorem weight_cap (x w y L m t : ℝ) (hm : 0 < m) (ht : 0 < t)
    (hx : t^2 ≤ 3*x) (hw : 0 ≤ w) (hy : m^2*x*w ≤ 3*y)
    (hu : y ≤ L*t^2) : w ≤ 9*L/m^2 := by
  apply (le_div_iff₀ (by positivity : 0 < m^2)).mpr
  apply (mul_le_mul_iff_left₀ (show 0 < t^2 by positivity)).mp
  nlinarith [mul_le_mul_of_nonneg_right hx (show 0 ≤ w*m^2 by positivity)]

theorem scale (a b p q x : ℝ) (hx : 0 ≤ x)
    (h : a^2+x*b^2 ≤ p^2) (hq : q^2 ≤ 1) :
    (a*q)^2 ≤ p^2 := by
  rw [mul_pow]
  nlinarith [mul_nonneg hx (sq_nonneg b),mul_le_mul_of_nonneg_left hq (sq_nonneg a)]

end DiscreteGeometry.LongSix
