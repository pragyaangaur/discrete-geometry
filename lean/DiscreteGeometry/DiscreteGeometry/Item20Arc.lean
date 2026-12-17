import Mathlib

/-! Even minors of the ordered skew sign kernel. -/
noncomputable section
namespace DiscreteGeometry.Arc
open Matrix Finset
variable {n : ℕ}

def steps (f : Fin n → ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  of fun i j => if j.val < f i then -1 else 1

lemma lower_pos (n : ℕ) : 0 < (steps (n := n) Fin.val).det := by
  cases n with
  | zero => simp
  | succ m =>
    let B : Matrix (Fin (m+1)) (Fin (m+1)) ℝ := of fun i j =>
      if j = 0 then (if i = 0 then 1 else -1) else if i = j then 2 else 0
    have he : (steps (n := m+1) Fin.val).det = B.det := by
      apply det_eq_of_forall_col_eq_smul_add_pred (fun _ => 1)
      · intro i
        by_cases h : i = 0
        · simp [steps, B,h]
        · have hpos : 0 < i := lt_of_le_of_ne (Fin.zero_le i) (Ne.symm h)
          simp [steps,B,h,hpos]
      · intro i j
        simp only [steps, B, of_apply, Fin.val_succ, Fin.val_castSucc, Fin.ext_iff, Fin.val_zero, one_mul, Nat.succ_ne_zero, ite_false]
        split_ifs <;> norm_num <;> omega
    have hl : B.IsLowerTriangular := by
      intro i j hij
      change i < j at hij
      have hj : j ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le i) hij)
      simp [B, hj, ne_of_lt hij]
    rw [he, det_of_isLowerTriangular B hl]
    apply prod_pos
    intro i _
    simp [B]
    split_ifs <;> norm_num

lemma upper_pos (hn : Even n) :
    0 < (steps (n := n) (fun i => i.val + 1)).det := by
  have he : steps (n := n) (fun i => i.val + 1) = -(steps Fin.val)ᵀ := by
    ext i j
    change (if j.val < i.val + 1 then (-1:ℝ) else 1) = -(if i.val < j.val then -1 else 1)
    split_ifs <;> norm_num <;> omega
  rw [he, det_neg, det_transpose, Fintype.card_fin, hn.neg_one_pow, one_mul]
  exact lower_pos n

theorem step_nonneg (hn : Even n) (f : Fin n → ℕ) (hf : Monotone f)
    (hb : ∀ i, f i ≤ n) : 0 ≤ (steps f).det := by
  by_cases hi : Function.Injective f
  · have hm := hf.strictMono_of_injective hi
    by_cases ht : ∃ j, f j = n
    · obtain ⟨j,hj⟩ := ht
      by_cases hz : ∃ i, f i = 0
      · obtain ⟨i,hi0⟩ := hz
        have hne : i ≠ j := by intro h; subst i; have := j.isLt; omega
        have hsum : steps f i + (1:ℝ) • steps f j = 0 := by
          ext k
          simp [steps, hi0, hj, k.isLt]
        rw [← det_updateRow_add_smul_self (steps f) hne 1, hsum,
          det_eq_zero_of_row_eq_zero i (by intro k; simp)]
      · push Not at hz
        let g : Fin n → Fin n := fun i => ⟨f i - 1, by have := hb i; have := i.isLt; omega⟩
        have hg : StrictMono g := by
          intro a b hab
          have := hm hab
          change f a - 1 < f b - 1
          have := hz a
          omega
        have eq : f = fun i => i.val + 1 := by
          funext i
          have h := congrArg Fin.val (congrFun hg.eq_id i)
          change f i - 1 = i.val at h
          have := hz i
          omega
        rw [eq]
        exact (upper_pos hn).le
    · push Not at ht
      let g : Fin n → Fin n := fun i => ⟨f i, lt_of_le_of_ne (hb i) (ht i)⟩
      have hg : StrictMono g := fun _ _ h => hm h
      have eq : f = Fin.val := funext fun i => congrArg Fin.val (congrFun hg.eq_id i)
      rw [eq]
      exact (lower_pos n).le
  · unfold Function.Injective at hi
    push Not at hi
    obtain ⟨i,j,hij,hne⟩ := hi
    rw [det_zero_of_row_eq hne (by funext k; simp [steps,hij])]

/-- Columns of the sign kernel at ties are averages of the two limits.
We work row-wise and allow an arbitrary subset of the rows to be averaged. -/
def blend (f g : Fin n → ℕ) (S : Finset (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  of fun i j => if i ∈ S then (steps f i j + steps g i j) / 2 else steps f i j

lemma split_row (f g : Fin n → ℕ) (S : Finset (Fin n)) (i : Fin n) (hi : i ∉ S) :
    (blend f g (insert i S)).det =
      ((blend f g S).det + (blend (Function.update f i (g i)) g S).det)/2 := by
  let A := blend f g S
  have hm : blend f g (insert i S) =
      updateRow A i ((2:ℝ)⁻¹ • (A i + steps g i)) := by
    ext j k
    by_cases h : j = i
    · subst j
      simp [A,blend,hi]
      ring
    · simp [A,blend,h]
  have he : updateRow A i (steps g i) = blend (Function.update f i (g i)) g S := by
    ext j k
    by_cases h : j = i
    · subst j
      simp [blend,hi,steps]
    · simp [blend,A,steps,h]
  rw [hm, det_updateRow_smul, det_updateRow_add, updateRow_eq_self, he]
  unfold A
  ring

theorem lower_bound (hn : Even n) (f g : Fin n → ℕ) (hb : ∀ i, g i ≤ n)
    (hs : ∀ i, f i ≤ g i) (ho : ∀ i j, i < j → g i ≤ f j) (S : Finset (Fin n)) :
    0 ≤ (steps f).det ∧ (steps f).det / 2^S.card ≤ (blend f g S).det := by
  induction S using Finset.induction_on generalizing f with
  | empty =>
    have hm : Monotone f := by
      intro i j hij
      rcases hij.eq_or_lt with rfl|h
      · exact le_rfl
      · exact (hs i).trans (ho i j h)
    have he : blend f g ∅ = steps f := by ext; simp [blend]
    exact ⟨step_nonneg hn f hm (fun i => (hs i).trans (hb i)), by simp [he]⟩
  | @insert i S hi ih =>
    obtain ⟨hp,hq⟩ := ih f hs ho
    have ha (j) : f j ≤ Function.update f i (g i) j := by
      by_cases h : j = i <;> simp [h,hs]
    have hc (j) : Function.update f i (g i) j ≤ g j := by
      by_cases h : j = i <;> simp [h,hs]
    obtain ⟨hr,ht⟩ := ih _ hc (fun j k hjk => (ho j k hjk).trans (ha k))
    have h0 := le_trans (div_nonneg hr (by positivity)) ht
    refine ⟨hp, ?_⟩
    rw [split_row f g S i hi, card_insert_of_notMem hi, pow_succ, ← div_div]
    linarith

def cut (c : Fin n → ℕ) (t : ℕ) : ℕ := #{j | c j < t}

lemma cut_spec {c : Fin n → ℕ} (hc : StrictMono c) (j : Fin n) (t : ℕ) :
    j.val < cut c t ↔ c j < t := by
  constructor
  · intro h
    by_contra! hn
    have hsub : {k ∈ (univ : Finset (Fin n)) | c k < t} ⊆ Finset.Iio j := by
      intro k hk
      exact mem_Iio.mpr (hc.lt_iff_lt.mp (lt_of_lt_of_le (mem_filter.mp hk).2 hn))
    have he := card_le_card hsub
    rw [Fin.card_Iio] at he
    exact (not_lt.mpr he) h
  · intro h
    have hsub : Finset.Iic j ⊆ {k ∈ (univ : Finset (Fin n)) | c k < t} := by
      intro k hk
      exact mem_filter.mpr ⟨mem_univ _, lt_of_le_of_lt (hc.monotone (mem_Iic.mp hk)) h⟩
    have he := card_le_card hsub
    rw [Fin.card_Iic] at he
    exact he

def skew (r c : Fin n → ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  of fun i j => if r i < c j then 1 else if c j < r i then -1 else 0

theorem even_minor (hn : Even n) {r c : Fin n → ℕ} (hr : StrictMono r)
    (hc : StrictMono c) : 0 ≤ (skew r c).det := by
  let f i := cut c (r i)
  let g i := cut c (r i + 1)
  have hm : Monotone (cut c) := by
    intro a b hab
    apply card_le_card
    intro k hk
    exact mem_filter.mpr ⟨mem_univ _, lt_of_lt_of_le (mem_filter.mp hk).2 hab⟩
  have hb (i) : g i ≤ n := by
    unfold g cut
    exact (card_filter_le _ _).trans (by simp)
  have hs (i) : f i ≤ g i := hm (Nat.le_succ _)
  have ho (i j) (h : i < j) : g i ≤ f j := hm (hr h)
  have he : skew r c = blend f g univ := by
    ext i j
    simp only [skew, blend, mem_univ, ite_true, steps, of_apply, f, g, cut_spec hc]
    split_ifs <;> norm_num <;> omega
  rw [he]
  obtain ⟨hp,hq⟩ := lower_bound hn f g hb hs ho univ
  exact le_trans (div_nonneg hp (by positivity)) hq

end DiscreteGeometry.Arc
