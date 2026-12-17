import Mathlib

/-! Seven steps with one distinguished weight. Algebra of the phase equation,
the tail of the parameter interval, and the loss condition for path trees. -/
namespace DiscreteGeometry.SevenWeight

def den (p q : ℝ) := -p^3 + 15*p^2*q - 15*p*q^2 + q^3
def num (p q : ℝ) := 6*p^3 - 20*p^2*q + 6*p*q^2

theorem phase_identity (t x : ℝ) :
    (((t : ℂ) + Complex.I)^6 * ((t : ℂ) + x*Complex.I)).im =
    num (t^2) 1 - x*den (t^2) 1 := by
  simp only [show (6 : ℕ) = 1+1+1+1+1+1 from rfl, pow_add, pow_one,
    Complex.mul_im, Complex.mul_re, Complex.add_im, Complex.add_re, Complex.ofReal_im,
    Complex.ofReal_re, Complex.I_im, Complex.I_re, den, num]
  ring

theorem den_positive (m : ℝ) (h : 3 < m) (hh : m < 7+4*Real.sqrt 3) :
    0 < den m 1 := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have ht : (1:ℝ) < Real.sqrt 3 := by nlinarith [Real.sqrt_nonneg 3]
  have he : den m 1 = (m-1)*(7+4*Real.sqrt 3-m)*(m-7+4*Real.sqrt 3) := by
    unfold den
    linear_combination 16*(1-m)*hs
  rw [he]
  exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)

theorem phase_ratio (m x : ℝ) (h : 3 < m) (hh : m < 7+4*Real.sqrt 3)
    (he : num m 1 - x*den m 1 = 0) : x = num m 1 / den m 1 := by
  apply (eq_div_iff (den_positive m h hh).ne').mpr
  linarith

theorem scaled_entry (p q a b e : ℝ) (hq : 0 < q) (hd : 0 < den p q) :
    q*den p q * ((p/q)*(6+num p q/den p q)*e -
     (a+(num p q/den p q)*(b-a))) =
    p*(6*den p q+num p q)*e - q*((den p q-num p q)*a+num p q*b) := by
  field_simp
  ring

theorem tail_factor (z : ℝ) :
    den (6+14*z) (1+z) = (5+13*z)*(47+110*z-z^2) := by
  unfold den
  ring

theorem tail_positive (z : ℝ) (hz : 0 ≤ z) (hd : 0 < den (6+14*z) (1+z)) :
    0 < 47+110*z-z^2 := by
  rw [tail_factor] at hd
  exact pos_of_mul_pos_right hd (by linarith)

theorem loss_certificate {α : Type*} (lost : Set α) (bad : Set (Set α))
    (cert : Set α → Prop)
    (cover : ¬ (∃ J ⊆ lost, cert J) → ∃ K ∈ bad, lost ⊆ K)
    (hit : ∀ K ∈ bad, ∃ i j : α, i ∉ K ∧ j ∉ K ∧ (i ∈ lost ∨ j ∈ lost)) :
    ∃ J ⊆ lost, cert J := by
  by_contra hn
  obtain ⟨K,hK,hs⟩ := cover hn
  obtain ⟨i,j,hi,hj,hij⟩ := hit K hK
  exact hij.elim (fun h => hi (hs h)) (fun h => hj (hs h))

end DiscreteGeometry.SevenWeight
