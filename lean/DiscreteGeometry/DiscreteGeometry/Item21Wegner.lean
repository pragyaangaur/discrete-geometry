import Mathlib

/-! Local contacts, rounding, and transfer between polygon and disk minima. -/
namespace DiscreteGeometry.Wegner

/-- The rational rotation of the retained contact is still a unit vector. -/
lemma retained {x y : ℝ} (h : x^2+y^2 = 1) (t : ℝ) :
    (((1-t^2)*x-2*t*y)/(1+t^2))^2 + (((1-t^2)*y+2*t*x)/(1+t^2))^2 = 1 := by
  have hp : 0 < 1+t^2 := by positivity
  field_simp
  linear_combination (1+t^2)^2*h

/-- A contact on the positive side of the retained radius opens linearly. -/
lemma opening {x y a b t d : ℝ} (hu : x^2+y^2 = 1) (hv : a^2+b^2 = 1)
    (hd : d ≤ x*b-y*a) (ht : 0 < t) (hs : 2*t ≤ d) (hb : t ≤ 1) :
    d*t/2 ≤ a*(((1-t^2)*x-2*t*y)/(1+t^2)-x) +
      b*(((1-t^2)*y+2*t*x)/(1+t^2)-y) := by
  have hp : 0 < 1+t^2 := by positivity
  have hc : a*x+b*y ≤ 1 := by nlinarith [sq_nonneg (a-x), sq_nonneg (b-y)]
  have h1 : d/2 ≤ x*b-y*a-t*(a*x+b*y) := by nlinarith
  have h2 : d*(1+t^2) ≤ 2*d := by
    nlinarith [mul_nonneg (show 0 ≤ d by linarith) (show 0 ≤ 1-t^2 by nlinarith)]
  have h3 := mul_le_mul_of_nonneg_left h1 ht.le
  have h4 := mul_le_mul_of_nonneg_left h2 ht.le
  field_simp
  linarith

lemma projection_gap {a b x y g : ℝ} (hu : a^2+b^2 = 1) (hg : 0 ≤ g)
    (h : 1+g ≤ a*x+b*y) : 1+g ≤ Real.sqrt (x^2+y^2) := by
  have he : (a*x+b*y)^2 ≤ x^2+y^2 := by
    linear_combination x^2*hu + y^2*hu + sq_nonneg (a*y-b*x)
  exact (Real.le_sqrt (by linarith) (by positivity)).mpr (by nlinarith)

lemma rounded_gap {r s e u c t : ℝ} (h : 1+c*t ≤ r) (herr : r ≤ s+2*e)
    (hmargin : 2*e+u < c*t) : 1+u < s := by linarith

/-- Transfer the disk bound through the mixed area formula. -/
lemma transfer {area p mix A D L : ℝ}
    (hw : D+(2-Real.sqrt 3)/4*L ≤ area+p/2) (hm : p/2 ≤ mix) :
    A+D+(2-Real.sqrt 3)/4*L ≤ area+mix+A ∧
    (A+D+(2-Real.sqrt 3)/4*L = area+mix+A ↔
    D+(2-Real.sqrt 3)/4*L = area+p/2 ∧ p/2 = mix) := by
  constructor
  · linarith
  · constructor
    · intro he
      constructor <;> linarith
    · rintro ⟨h1,h2⟩
      linarith

/-- Matching the triangular value for arbitrarily large indices forces the
disk value once the approximation error is bounded by C / k. -/
theorem converse {disk target C : ℝ} (hu : disk ≤ target)
    (h : ∀ N : ℕ, ∃ k : ℕ, N < k ∧ target ≤ disk+C/k) : disk = target := by
  by_contra hn
  have hp := lt_of_le_of_ne hu hn
  obtain ⟨N,hN⟩ := exists_nat_gt (C/(target-disk))
  obtain ⟨k,hk,hb⟩ := h N
  have hk' : (N : ℝ) < k := by exact_mod_cast hk
  have he := (div_lt_iff₀ (sub_pos.mpr hp)).mp (hN.trans hk')
  have hk0 : 0 < (k : ℝ) := lt_of_le_of_lt (by positivity) hk'
  linarith [(div_lt_iff₀ hk0).mpr (show C < (target-disk)*k by linarith)]

/-- The first variation of twice the area of an equilateral triangle,
in coordinates (0,0), (1,0), (1/2,r/2) with r = sqrt 3.
The first vertex is fixed. -/
lemma triangle_rate (x y u v r : ℝ) (hr : r^2 = 3) :
    r*(x*r/2-y/2+v) =
      x + (u/2+r*v/2) + ((x-u)/2+r*(v-y)/2) := by
  linear_combination x/2*hr

lemma strict_gain {a b m t c : ℝ} (ht : 0 < t) (hc : 0 < c)
    (ha : c*t ≤ a) (hb : -(c/4)*t ≤ b) (hm : -(c/4)*t ≤ m) :
    0 < a+b+m := by linarith [mul_pos hc ht]

end DiscreteGeometry.Wegner
