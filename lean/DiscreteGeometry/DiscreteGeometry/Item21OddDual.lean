import Mathlib

namespace DiscreteGeometry.OddDual

theorem convex_gap {ι : Type*} (I : Finset ι) (w g : ι → ℝ) (h : ℝ)
    (hw : ∀ i ∈ I, 0 ≤ w i) (hs : ∑ i ∈ I, w i = 1)
    (hg : ∀ i ∈ I, 0 < g i ∧ g i ≤ h) :
    0 < ∑ i ∈ I, w i*g i ∧ ∑ i ∈ I, w i*g i ≤ h := by
  constructor
  · by_contra! h0
    have h1 : ∀ i ∈ I, w i = 0 := by
      intro i hi
      have hi' := Finset.single_le_sum
        (f := fun j => w j*g j) (fun j hj => mul_nonneg (hw j hj) (hg j hj).1.le) hi
      exact le_antisymm (le_of_mul_le_mul_right (by simpa using hi'.trans h0 :
        w i*g i ≤ 0*g i) (hg i hi).1) (hw i hi)
    linarith [Finset.sum_eq_zero h1]
  · calc
      _ ≤ ∑ i ∈ I, w i*h :=
        Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hg i hi).2 (hw i hi)
      _ = h := by rw [← Finset.sum_mul, hs, one_mul]

theorem erase_origin {ι : Type*} (I : Finset ι) (w a b x y : ι → ℝ) (u v : ℝ)
    (ha : ∑ i ∈ I, w i*a i = 0) (hb : ∑ i ∈ I, w i*b i = 0) :
    ∑ i ∈ I, w i*(a i*x i+b i*y i) =
      ∑ i ∈ I, w i*(a i*(x i-u)+b i*(y i-v)) := by
  calc
    _ = ∑ i ∈ I, (w i*(a i*(x i-u)+b i*(y i-v))+
        w i*a i*u+w i*b i*v) := by apply Finset.sum_congr rfl; intros; ring
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, ← Finset.sum_mul, ha, hb]; ring

theorem small_charge (d : ℕ) (x m q h : ℝ)
    (hd : d ≠ 0) (hm : 0 ≤ m) (hmx : m < x) (hh : 0 < h)
    (hx : h*x^d = 1) (hq : q ≤ h) (hn : 1 ≤ q*m^d) : False := by
  have ht := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hmx hm hd) hh
  linarith [mul_le_mul_of_nonneg_right hq (pow_nonneg hm d)]

theorem chain_direction {ι : Type*} (I : Finset ι) (w a b x y : ι → ℝ)
    (u v h X M : ℝ) (d : ℕ) (hd : d ≠ 0)
    (hw : ∀ i ∈ I, 0 ≤ w i) (hs : ∑ i ∈ I, w i = 1)
    (hg : ∀ i ∈ I, 0 < a i*x i+b i*y i ∧ a i*x i+b i*y i ≤ h)
    (ha : ∑ i ∈ I, w i*a i = 0) (hb : ∑ i ∈ I, w i*b i = 0)
    (hm : 0 ≤ M) (hmx : M < X) (hh : 0 < h) (hx : h*X^d=1)
    (norm : ∀ z : ℝ, z = ∑ i ∈ I, w i*(a i*(x i-u)+b i*(y i-v)) →
      0 < z → 1 ≤ z*M^d) : False := by
  obtain ⟨hp, hl⟩ := convex_gap I w _ h hw hs hg
  exact small_charge d X M _ h hd hm hmx hh hx hl
    (norm _ (erase_origin I w a b x y u v ha hb) hp)

theorem bin_width (a b r : ℝ) (j : ℕ) (ha : j*r ≤ a)
    (hb : b < (j+1)*r) : b-a < r := by linarith

theorem bins (I : Finset ℕ) (m : ℕ → ℝ) (r T : ℝ) (f : ℕ → ℕ)
    (hf : ∀ i ∈ I, (f i : ℝ)*r ≤ m i+r)
    (ht : ∑ i ∈ I, m i ≤ T) :
    (∑ i ∈ I, (f i : ℝ))*r ≤ T+I.card*r := by
  rw [Finset.sum_mul]
  have he := Finset.sum_le_sum hf
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at he
  linarith

theorem projection_sum (I : Finset ℕ) (p : ℕ → ℝ) (a T E : ℝ)
    (h : ∀ i ∈ I, a ≤ p i) (ht : ∑ i ∈ I, p i ≤ T+E) :
    I.card*a ≤ T+E := by
  simpa using (Finset.sum_le_sum h).trans ht

theorem row_cone (x y a b : ℝ) (hx : |x| ≤ 5*y/2) (hy : 0 < y)
    (ha : |a| ≤ 1/10) (hb : 9/10 ≤ b) :
    y/2 < a*x+b*y := by
  have h := mul_le_mul ha hx (abs_nonneg x) (by norm_num)
  rw [← abs_mul] at h
  nlinarith [(abs_le.mp h).1]

theorem slope (a u c s h : ℝ) (hs : 0 < s)
    (hp : h*c ≤ u*c-|a| * s) : |a| ≤ c/s*(u-h) := by
  rw [div_mul_eq_mul_div, le_div_iff₀ hs]
  linarith

theorem wedge_midpoints (a c : ℝ) : (a+c)/2-(a-c)/2=c := by ring

end DiscreteGeometry.OddDual
