import Mathlib

namespace DiscreteGeometry.OctDual

theorem irrational (a b : ℤ) : (2*a-1)^2 ≠ 2*b^2 := by
  intro h
  have ha : (2*a-1)^2 = 2*(2*a^2-2*a)+1 := by ring
  omega

theorem norm_product (x y z : ℝ) (hz : z^2=2) :
    (x+z*y)*(x-z*y)=x^2-2*y^2 := by
  linear_combination -y^2*hz

theorem charged (a b h m : ℝ) (hh : 0 ≤ h)
    (hn : 1 ≤ |a*b|) (ha : |a| ≤ 2*h) (hb : |b| ≤ 10*m) : 1 ≤ 20*h*m := by
  rw [abs_mul] at hn
  nlinarith [mul_le_mul ha hb (abs_nonneg b) (by positivity)]

theorem progress (x y : ℝ) (h : |x| ≤ y) (hp : 0 < y) :
    1/3 < y/(2*Real.sqrt (x^2+y^2)) := by
  have hs : 0 < Real.sqrt (x^2+y^2) := by positivity
  rw [lt_div_iff₀ (by positivity : 0 < 2*Real.sqrt (x^2+y^2))]
  have hx : x^2 ≤ y^2 := by nlinarith [sq_abs x, abs_nonneg x]
  nlinarith [Real.sq_sqrt (show 0 ≤ x^2+y^2 by positivity),
    mul_pos hp hs, sq_nonneg (Real.sqrt (x^2+y^2)-1.5*y)]

theorem tree (l b d m : ℕ) (hh : l+2*d+3*b ≤ 2*m)
    (he : l+b+d=m+1) : b+2 ≤ l := by omega

theorem chains (l b d c m : ℕ) (hb : b+2 ≤ l)
    (he : l+b+d+c=m+1) : m ≤ d+2*(l+c) := by omega

theorem range_cost (T h p m q n : ℝ)
    (ht : 1 ≤ T)
    (hc : m ≤ h*p) (hl : n ≤ T*m+q) (hq : q ≤ p) : n ≤ (1+T*h)*p := by
  nlinarith [mul_le_mul_of_nonneg_left hc (show 0 ≤ T by linarith)]

theorem layer (x : ℝ) (hx : 0 ≤ x) (m : ℕ) :
    (∑ i ∈ Finset.range m, (if (2:ℝ)^i < x then 2^i else 0)) ≤ 2*x := by
  induction m with
  | zero => simp; positivity
  | succ m ih =>
    rw [Finset.sum_range_succ]
    split_ifs with h
    · have he : (∑ i ∈ Finset.range m, (if (2:ℝ)^i < x then 2^i else 0))
          ≤ ∑ i ∈ Finset.range m, (2:ℝ)^i := by
        apply Finset.sum_le_sum
        intro i _
        split <;> first | exact le_rfl | positivity
      have hg : (∑ i ∈ Finset.range m, (2:ℝ)^i) = 2^m-1 := by
        clear he h ih
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, ih, pow_succ]; ring
      linarith
    · linarith

theorem summation (I : Finset ℕ) (h p : ℕ → ℝ) (T n : ℝ)
    (ht : 0 ≤ T) (hi : ∀ i ∈ I, n ≤ T*(h i*p i))
    (hs : ∑ i ∈ I, h i*p i ≤ T) : I.card*n ≤ T^2 := by
  have he := Finset.sum_le_sum hi
  rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at he
  nlinarith [mul_le_mul_of_nonneg_left hs ht]


theorem cancel (a b u v : ℝ) :
    ((a+u)-a)-((b+u)-b)=0 ∧ ((a+v)-a)-((b+v)-b)=0 := by
  constructor <;> ring

theorem sharp (T h n m r : ℝ)
    (ht : 1 ≤ T) (hh : 0 < h) (hs : h^2*T=1)
    (hm : m ≤ h*T) (hr : r ≤ T/h) (hn : n ≤ T*m+r) :
    n ≤ 2*T*Real.sqrt T := by
  have he : h*T = Real.sqrt T := by
    have h0 : 0 ≤ T := by linarith
    have h1 : (h*T)^2=T := by linear_combination T*hs
    calc
      h*T = Real.sqrt ((h*T)^2) := (Real.sqrt_sq (mul_nonneg hh.le h0)).symm
      _ = Real.sqrt T := by rw [h1]
  have hl : 1/h = Real.sqrt T := by
    rw [← he, div_eq_iff hh.ne']
    nlinarith
  rw [he] at hm
  rw [div_eq_mul_one_div, hl] at hr
  nlinarith [mul_le_mul_of_nonneg_left hm (show 0 ≤ T by linarith)]

end DiscreteGeometry.OctDual
