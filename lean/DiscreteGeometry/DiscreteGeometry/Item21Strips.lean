import Mathlib

namespace DiscreteGeometry.Strips

theorem thin (w r h n : ℝ) (hr : 1 ≤ r) (hn : n = r^2)
    (ha : h ≤ 2*w) (hb : w*(h-8) ≤ 16*n) : h ≤ 24*r := by
  rcases le_total w r with hw|hw
  · linarith
  · by_contra! ht
    nlinarith [mul_le_mul_of_nonneg_right hw (show 0 ≤ h-8 by linarith)]

theorem triangle_strip (w x y X Y slope c n : ℝ)
    (hw : 0 < w) (hs : |slope| ≤ 2) (hx : |x-X| ≤ 4)
    (hp : |w*(y-c)-w*slope*x| ≤ 8*n)
    (hq : |w*(Y-c)-w*slope*X| ≤ 8*n) :
    w*(|y-Y|-8) ≤ 16*n := by
  have h := mul_le_mul hs hx (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at h
  have ha := mul_le_mul_of_nonneg_left (abs_le.mp h).1 hw.le
  have hb := mul_le_mul_of_nonneg_left (abs_le.mp h).2 hw.le
  obtain ⟨hl,hu⟩ := abs_le.mp hp
  obtain ⟨hl',hu'⟩ := abs_le.mp hq
  rcases le_total Y y with a|a
  · rw [abs_of_nonneg (sub_nonneg.mpr a)]
    linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr a)]
    linarith

theorem far (x y a : ℝ) (hx : x ≤ a) (hy : a+4 ≤ y) : 2 < |x-y| := by
  rw [abs_of_nonpos (by linarith : x-y ≤ 0)]
  linarith

theorem shear (x y u v r : ℝ) :
    (x+r*y)*v-y*(u+r*v)=x*v-y*u := by ring

theorem part_area (x y u v : ℝ) :
    (u-x)*(y+v) = (u*y-v*x)+(u*v-x*y) := by ring

theorem slope_order (x y z u v w : ℝ) (ha : x < y) (hb : y < z) :
    (v-u)/(y-x) < (w-v)/(z-y) ↔
    0 < (y-x)*(w-u)-(z-x)*(v-u) := by
  rw [div_lt_div_iff₀ (sub_pos.mpr ha) (sub_pos.mpr hb)]
  constructor <;> intro h <;> linarith

section Bellman

variable {S : Type*} (next : S → Finset S) (weight : S → S → ℝ)
  (value : S → ℝ)

def path : S → List S → Prop
  | _, [] => True
  | x, y::ys => y ∈ next x ∧ path y ys

def cost : S → List S → ℝ
  | _, [] => 0
  | x, y::ys => weight x y + cost y ys

def lastState : S → List S → S
  | x, [] => x
  | _, y::ys => lastState y ys

def tight : S → List S → Prop
  | _, [] => True
  | x, y::ys => value x = weight x y + value y ∧ tight y ys

theorem lower (bell : ∀ x, ∀ y ∈ next x, value x ≤ weight x y + value y)
    (x : S) (l : List S) (p : path next x l) :
    value x ≤ cost weight x l + value (lastState x l) := by
  induction l generalizing x with
  | nil => simp [cost,lastState]
  | cons y ys ih =>
    rw [path] at p
    rw [cost,lastState]
    linarith [bell x y p.1, ih y p.2]

theorem all_optima (bell : ∀ x, ∀ y ∈ next x, value x ≤ weight x y + value y)
    (x : S) (l : List S) (p : path next x l) :
    value x = cost weight x l + value (lastState x l) ↔ tight weight value x l := by
  induction l generalizing x with
  | nil => simp [cost,lastState,tight]
  | cons y ys ih =>
    rw [path] at p
    rw [cost,lastState,tight, ← ih y p.2]
    have h := bell x y p.1
    have g := lower next weight value bell y ys p.2
    constructor
    · intro h0; constructor <;> linarith
    · rintro ⟨a,b⟩; linarith

theorem attain (rank : S → ℕ)
    (dec : ∀ x, ∀ y ∈ next x, rank y < rank x)
    (step : ∀ x, (next x).Nonempty → ∃ y ∈ next x, value x = weight x y + value y)
    (x : S) : ∃ l, path next x l ∧ tight weight value x l ∧
      next (lastState x l) = ∅ := by
  induction x using WellFounded.induction (measure rank).wf with
  | h x ih =>
    by_cases hx : (next x).Nonempty
    · obtain ⟨y,hy,he⟩ := step x hx
      obtain ⟨l,hp,ht,hl⟩ := ih y (dec x y hy)
      exact ⟨y::l, ⟨hy,hp⟩, ⟨he,ht⟩, hl⟩
    · exact ⟨[], trivial, trivial, Finset.not_nonempty_iff_eq_empty.mp hx⟩

end Bellman
end DiscreteGeometry.Strips
