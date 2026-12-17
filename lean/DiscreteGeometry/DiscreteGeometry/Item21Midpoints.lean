import Mathlib

namespace DiscreteGeometry.Midpoints

/-- The first advance and its reflection do not overlap. -/
theorem disjoint {ι : Type*} (r : ι → ι) (u v : ι → ℝ)
    (lo : ∀ i, -2 ≤ u i + u (r i))
    (hi : ∀ i, v i + v (r i) ≤ 0)
    (step : ∀ i, v i = u i ∨ v i = u i + 2)
    (i : ι) (h : v i = u i + 2) :
    v (r i) = u (r i) ∧ u i + u (r i) = -2 := by
  rcases step (r i) with a|a
  · exact ⟨a, by linarith [lo i, hi i]⟩
  · linarith [lo i, hi i]

/-- The normalized trial estimate, with the full period variance subtracted. -/
theorem energy (E V A Y : ℝ)
    (hA : A ≤ 1/3) (hV : A ≤ V)
    (hY : Y ≤ A + 1/105 + 0.00283)
    (hE : (1-0.000108)*E ≤ (1+0.000108)*Y + 0.0000062) :
    E - V < (0.12:ℝ)^2 := by
  linarith

/-- The averaging field lies within 0.12 of the ordinary mean. -/
theorem field_bound (E V m f : ℝ)
    (h : (f-m)^2 ≤ E-V) (he : E-V < (0.12:ℝ)^2) :
    |f-m| < 0.12 := by
  rw [abs_lt]
  constructor <;> nlinarith [sq_nonneg (f-m-0.12), sq_nonneg (f-m+0.12)]

theorem midpoint (u v f₀ f g m l : ℝ)
    (hs : -f₀ - 1/2 < 0.006)
    (hb : |f₀-m| < 0.12) (hf : |f-m| < 0.12)
    (hg : |g-l| < 0.12) (hl : l ≤ 0)
    (hu : -2*(u-f)-2 < 0.006) (hv : 2*(v-g)-2 < 0.006)
    (hd : v=u+2) : -0.749 < u+1 ∧ u+1 < 0.123 := by
  rw [abs_lt] at hb hf hg
  constructor <;> linarith

theorem one_midpoint (z w : ℝ) (a : ℤ)
    (hz : -0.749 < z ∧ z < 0.123)
    (hw : -0.749 < w ∧ w < 0.123)
    (h : z-w = a) : z=w := by
  have lo : (-1:ℝ) < a := by linarith
  have hi : (a:ℝ) < 1 := by linarith
  have ha : -1 < a := by exact_mod_cast lo
  have hb : a < 1 := by exact_mod_cast hi
  rw [show a=0 by omega, Int.cast_zero] at h
  linarith

theorem opposite (z w : ℝ) (a : ℤ)
    (hz : -0.749 < z ∧ z < 0.123)
    (hw : -0.749 < w ∧ w < 0.123)
    (h : z+w = 2*a) : z = -w ∧ |z| < 0.123 := by
  have lo : (-1:ℝ) < a := by linarith
  have hi : (a:ℝ) < 1 := by linarith
  have ha : -1 < a := by exact_mod_cast lo
  have hb : a < 1 := by exact_mod_cast hi
  rw [show a=0 by omega, Int.cast_zero] at h
  rw [abs_lt]
  constructor
  · linarith
  · constructor <;> linarith

theorem two_choices (z x : ℝ) (a : ℤ)
    (hz : |z| < 0.123) (hx : -1.749 < x ∧ x < 1.123)
    (h : x = z-1+2*a) : x=z-1 ∨ x=z+1 := by
  rw [abs_lt] at hz
  have lo : (-1:ℝ) < a := by linarith
  have hi : (a:ℝ) < 2 := by linarith
  have ha : -1 < a := by exact_mod_cast lo
  have hb : a < 2 := by exact_mod_cast hi
  rcases show a=0 ∨ a=1 by omega with h0|h1
  · left; rw [h0, Int.cast_zero] at h; linarith
  · right; rw [h1, Int.cast_one] at h; linarith

theorem reflected_cost (a b c : ℝ) (ha : 0 ≤ a)
    (hc : c=a+b ∨ c=a-b ∨ c=b-a) : -|a-b| ≤ c := by
  rcases hc with h|h|h <;> linarith [le_abs_self (a-b), neg_le_abs (a-b)]

theorem positive_pair {ι : Type*} (Z : Finset ι) (a b c : ι → ℝ) (cross : ℝ)
    (hc : ∀ i ∈ Z, -|a i-b i| ≤ c i)
    (gap : (∑ i ∈ Z, |a i-b i|) < 2*cross) :
    0 < 2*cross + ∑ i ∈ Z, c i := by
  have h := Finset.sum_le_sum hc
  rw [Finset.sum_neg_distrib] at h
  linarith


/-- Projection onto a single basis coordinate preserves the vanishing
of the terms supported there, including signed summands. -/
theorem project {ι L : Type*} [AddCommGroup L] (I : Finset ι)
    (p : ι → Prop) [DecidablePred p] (f : ι → L) (π : L →+ L)
    (keep : ∀ i ∈ I, p i → π (f i) = f i)
    (kill : ∀ i ∈ I, ¬p i → π (f i) = 0)
    (hz : ∑ i ∈ I, f i = 0) : ∑ i ∈ I with p i, f i = 0 := by
  rw [Finset.sum_filter]
  calc
    _ = ∑ i ∈ I, π (f i) := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      by_cases h : p i
      · rw [ite_eq_left h, keep i hi h]
      · rw [ite_eq_right h, kill i hi h]
    _ = 0 := by rw [← map_sum, hz, map_zero]

theorem reflection_contradiction {ι : Type*} [Fintype ι] (r : Equiv.Perm ι)
    (cost : ι → ℝ) (hz : ∑ i, cost i = 0)
    (hn : ∀ i, 0 ≤ cost i + cost (r i))
    (hp : ∃ i, 0 < cost i + cost (r i)) : False := by
  obtain ⟨i,hi⟩ := hp
  have h : 0 < ∑ j, (cost j + cost (r j)) :=
    Finset.sum_pos' (fun j _ => hn j) ⟨i, Finset.mem_univ _, hi⟩
  rw [Finset.sum_add_distrib, Equiv.sum_comp r cost, hz] at h
  linarith

end DiscreteGeometry.Midpoints
