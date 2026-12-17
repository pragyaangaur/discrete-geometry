import Mathlib

namespace DiscreteGeometry.OneTurn
open Real

/-- Midpoint comparison for one increasing and one decreasing move. -/
theorem compare (a b c s : ℝ) (hs : 0 < s)
    (hu : 0 ≤ 2*s*a) (hl : 2*s*b ≤ 0) (h : c=a-b) : 0 ≤ c := by
  have ha := nonneg_of_mul_nonneg_right hu (by positivity : 0 < 2*s)
  have hb := nonpos_of_mul_nonpos_right hl (by positivity : 0 < 2*s)
  linarith

/-- Two extra copies of the chord difference appear at the next cut. -/
theorem update (a b t : ℝ) :
    2*(cos (b-(a+t))-cos (b-(a-t))) = 4*sin t*sin (b-a) := by
  rw [show b-(a+t)=b-a-t by ring, show b-(a-t)=b-a+t by ring,
    cos_sub, cos_add]
  ring

theorem interpolation (x y a b c : ℝ) :
    sin (b-a)*(x*cos c+y*sin c) =
    sin (b-c)*(x*cos a+y*sin a)+sin (c-a)*(x*cos b+y*sin b) := by
  simp only [sin_sub]
  ring

theorem propagation (x y a b c : ℝ) (hab : a < b) (hbc : b < c)
    (hac : c-a < π) (ha : 0 ≤ x*cos a+y*sin a)
    (hb : x*cos b+y*sin b ≤ 0) : x*cos c+y*sin c ≤ 0 := by
  have h1 := sin_pos_of_pos_of_lt_pi (by linarith : 0 < b-a) (by linarith)
  have h2 := sin_pos_of_pos_of_lt_pi (by linarith : 0 < c-b) (by linarith)
  have h3 := sin_pos_of_pos_of_lt_pi (by linarith : 0 < c-a) hac
  have hh := interpolation x y a b c
  rw [show b-c = -(c-b) by ring, sin_neg] at hh
  apply nonpos_of_mul_nonpos_right _ h1
  rw [hh]
  exact add_nonpos (mul_nonpos_of_nonpos_of_nonneg (by linarith) ha)
    (mul_nonpos_of_nonneg_of_nonpos h3.le hb)

theorem no_return (x y a b c z : ℝ) (hab : a < b) (hbc : b < c)
    (hac : c-a < π) (ha : 0 ≤ x*cos a+y*sin a)
    (hb : x*cos b+y*sin b ≤ 0) (hz : z < x*cos c+y*sin c)
    (hc : 0 ≤ z) : False :=
  (not_lt_of_ge hc) (hz.trans_le (propagation x y a b c hab hbc hac ha hb))

/-- A separator with zero constant coefficient. -/
theorem expansion (u v x y d : ℝ) (h : x^2+y^2=1) :
    (u*x+v*y-d)*(v+2*d*y) =
    v*u*x+(v^2-2*d^2)*y+d*u*(2*x*y)-d*v*(x^2-y^2) := by
  linear_combination d*v*h

theorem separator (u v x y d : ℝ) (hv : 0 < v) (hy : 0 < y) (hd : 0 < d)
    (h : x^2+y^2=1) (w : ℝ) (hw : 0 < w*(u*x+v*y-d)) :
    0 < w*(v*u*x+(v^2-2*d^2)*y+d*u*(2*x*y)-d*v*(x^2-y^2)) := by
  rw [← expansion u v x y d h, ← mul_assoc]
  exact mul_pos hw (by positivity)

theorem cancellation {ι : Type*} (s : Finset ι) (x y w : ι → ℝ) (u v d : ℝ)
    (hs : s.Nonempty) (hv : 0 < v) (hd : 0 < d)
    (hy : ∀ i ∈ s, 0 < y i) (hn : ∀ i ∈ s, x i^2+y i^2=1)
    (hw : ∀ i ∈ s, 0 < w i*(u*x i+v*y i-d))
    (h1 : ∑ i ∈ s, w i*x i = 0) (h2 : ∑ i ∈ s, w i*y i = 0)
    (h3 : ∑ i ∈ s, w i*(2*x i*y i) = 0)
    (h4 : ∑ i ∈ s, w i*(x i^2-y i^2) = 0) : False := by
  have hp := Finset.sum_pos (s := s) (fun i hi =>
    separator u v (x i) (y i) d hv (hy i hi) hd (hn i hi) (w i) (hw i hi)) hs
  -- Collect the four moments before applying their vanishing.
  have he : ∑ i ∈ s, w i*(v*u*x i+(v^2-2*d^2)*y i+d*u*(2*x i*y i)-d*v*(x i^2-y i^2)) =
      v*u*(∑ i ∈ s, w i*x i)+(v^2-2*d^2)*(∑ i ∈ s, w i*y i)+
      d*u*(∑ i ∈ s, w i*(2*x i*y i))-d*v*(∑ i ∈ s, w i*(x i^2-y i^2)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [h1,h2,h3,h4] at he
  linarith

/-- Vector fields at adjacent mismatches give the one-turn property. -/
theorem runs (X Y θ σ : ℕ → ℝ) (i j : ℕ) (hij : i+1 < j)
    (hang : ∀ a b, i ≤ a → a < b → b ≤ j →
      θ a < θ b ∧ θ b - θ a < π)
    (hstep : ∀ a b, i ≤ a → a < b → b ≤ j →
      X (a+1)*cos (θ b)+Y (a+1)*sin (θ b) =
      X a*cos (θ b)+Y a*sin (θ b)+σ a*sin (θ b-θ a))
    (hstart : 0 ≤ X (i+1)*cos (θ i)+Y (i+1)*sin (θ i))
    (hnext : X (i+1)*cos (θ (i+1))+Y (i+1)*sin (θ (i+1)) ≤ 0)
    (hneg : ∀ a, i < a → a < j → σ a < 0) :
    X j*cos (θ j)+Y j*sin (θ j) < 0 := by
  have init := propagation _ _ _ _ _ (hang i (i+1) le_rfl (by omega) hij.le).1
    (hang (i+1) j (by omega) hij le_rfl).1
    (hang i j le_rfl (by omega) le_rfl).2 hstart hnext
  let f := fun a => X a*cos (θ j)+Y a*sin (θ j)
  have down : ∀ a, i < a → a < j → f (a+1) < f a := by
    intro a ha hb
    obtain ⟨hs,ht⟩ := hang a j ha.le hb le_rfl
    dsimp [f]
    rw [hstep a j ha.le hb le_rfl]
    exact add_lt_of_neg_right _ (mul_neg_of_neg_of_pos (hneg a ha hb)
      (sin_pos_of_pos_of_lt_pi (sub_pos.mpr hs) ht))
  have aux : ∀ a, i+1 < a → a ≤ j → f a < 0 := by
    intro a
    induction a with
    | zero => omega
    | succ a ih =>
      intro ha hb
      have h := down a (by omega) (by omega)
      rcases eq_or_lt_of_le (show i+1 ≤ a by omega) with he|he
      · subst a; exact h.trans_le init
      · exact h.trans (ih he (by omega))
  exact aux j hij le_rfl

end DiscreteGeometry.OneTurn
