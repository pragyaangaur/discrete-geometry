import DiscreteGeometry.DimCircuit

/-!
# Item 12 in every dimension: the alternating path reaches the volume of the star

Let `t₀, …, t_k` be vectors in `ℝ^k` and let `Mᵢ` be the determinant of the `k` vectors other
than `tᵢ`, kept in increasing order (`minor t i`). Assume every `Mᵢ > 0`.

* `cramer`: `∑ᵢ (−1)ⁱ Mᵢ tᵢ = 0`.
* `path_volume`: the path with vertices `p₀ = 0` and `p_v = t₀ + ⋯ + t_{v−1}` (`pathPt`) has hull
  volume `(M₀ + ⋯ + M_k) / k!`.
* `star_volume`: the star with segments `[0, sᵢ]`, `sᵢ = (−1)ⁱ tᵢ`, has the same hull volume.
* `path_hull_eq`, `star_hull_eq`: the hulls of the unions of segments.

The path is the union of the segments `[p_u, p_u + t_u]`, so it uses the same segments as the
star up to translation and reversal. With Gori's upper bound `vol ≤ (1/k!) ∑ |Mᵢ|` for connected
systems with these directions and the fact that a maximising family has no vanishing minor
(the argument for item 12, Step 0), both are maximisers, which shows that the maximising star is not
unique.

Proof. The points `p₀, …, p_{k+1}` satisfy the affine relation with coefficients
`λ_v = μ_{v−1} − μ_v`, `μ_u = (−1)ᵘ M_u` (`lam`), since `∑ μ_u (p_{u+1} − p_u) = ∑ μ_u t_u = 0`.
Its value is `(−1)^{v+1} D_v` with `D_v = M_{v−1} + M_v` (`lam_eq`), and `D_v` is the determinant
of the consecutive differences of the points other than `p_v` (`det_diff`). The circuit lemma
(`circuit_volume`) gives the volume as `∑_{λ_v > 0} D_v / k!`, which is half of `∑_v D_v / k!`
because `∑ λ_v = 0`, and `∑_v D_v = 2 ∑ Mᵢ`.
-/

open MeasureTheory Set

namespace DiscreteGeometry.Dim

attribute [local instance] Classical.propDecidable

variable {k : ℕ}

/-- The minor omitting `tᵢ`: the matrix with columns `t_{i.succAbove m}`. -/
noncomputable def minor (t : Fin (k + 1) → (Fin k → ℝ)) (i : Fin (k + 1)) : ℝ :=
  Matrix.det (Matrix.of fun j m => t (i.succAbove m) j)

/-- **Cramer's relation.** -/
theorem cramer (t : Fin (k + 1) → (Fin k → ℝ)) :
    ∑ i : Fin (k + 1), ((-1 : ℝ) ^ (i : ℕ) * minor t i) • t i = 0 := by
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  let A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := fun r u =>
    (Fin.cons (t u j) (fun r' => t u r') : Fin (k + 1) → ℝ) r
  have hA : A.det = 0 := Matrix.det_zero_of_row_eq (Fin.succ_ne_zero j).symm (by
    funext u; simp [A])
  rw [Matrix.det_succ_row_zero] at hA
  rw [← hA]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [A, Fin.cons_zero, Matrix.submatrix, Fin.cons_succ, minor]
  ring

lemma val_succAbove {n : ℕ} (i : Fin (n + 1)) (m : Fin n) :
    (i.succAbove m : ℕ) = if (m : ℕ) < i then (m : ℕ) else (m : ℕ) + 1 := by
  by_cases h : m.castSucc < i
  · rw [Fin.succAbove_of_castSucc_lt _ _ h]
    rw [Fin.lt_def, Fin.val_castSucc] at h
    simp [h]
  · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp h)]
    rw [Fin.lt_def, Fin.val_castSucc] at h
    simp [h]

/-- The vertices of the path. -/
noncomputable def pathPt (t : Fin (k + 1) → (Fin k → ℝ)) (v : Fin (k + 2)) : Fin k → ℝ :=
  ∑ u : Fin (k + 1), if (u : ℕ) < v then t u else 0

lemma pathPt_sub (t : Fin (k + 1) → (Fin k → ℝ)) (a b : Fin (k + 2)) :
    pathPt t b - pathPt t a = ∑ u : Fin (k + 1), if (a : ℕ) ≤ u ∧ (u : ℕ) < b then t u
      else (if (b : ℕ) ≤ u ∧ (u : ℕ) < a then -t u else 0) := by
  rw [pathPt, pathPt, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  split_ifs <;> first | (exfalso; omega) | simp

lemma pathPt_step (t : Fin (k + 1) → (Fin k → ℝ)) (u : Fin (k + 1)) :
    pathPt t u.succ - pathPt t u.castSucc = t u := by
  rw [pathPt_sub]
  rw [Finset.sum_eq_single u]
  · simp
  · intro w _ hw
    have : (w : ℕ) ≠ u := fun e => hw (Fin.ext e)
    simp only [Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> first | rfl | omega
  · simp

/-- The coefficients `μ_u = (−1)ᵘ M_u`, extended by `0`. -/
noncomputable def mu (t : Fin (k + 1) → (Fin k → ℝ)) (n : ℕ) : ℝ :=
  if h : n < k + 1 then (-1 : ℝ) ^ n * minor t ⟨n, h⟩ else 0

/-- The minors extended by `0`. -/
noncomputable def Mn (t : Fin (k + 1) → (Fin k → ℝ)) (n : ℕ) : ℝ :=
  if h : n < k + 1 then minor t ⟨n, h⟩ else 0

/-- `D_v = M_{v−1} + M_v`. -/
noncomputable def Dv (t : Fin (k + 1) → (Fin k → ℝ)) (v : Fin (k + 2)) : ℝ :=
  (if (v : ℕ) = 0 then 0 else Mn t ((v : ℕ) - 1)) + Mn t v

/-- The affine relation of the path. -/
noncomputable def lam (t : Fin (k + 1) → (Fin k → ℝ)) (v : Fin (k + 2)) : ℝ :=
  ∑ u : Fin (k + 1), mu t u * ((if (v : ℕ) = u + 1 then 1 else 0) - (if (v : ℕ) = u then 1 else 0))

lemma mu_fin (t : Fin (k + 1) → (Fin k → ℝ)) (u : Fin (k + 1)) :
    mu t u = (-1 : ℝ) ^ (u : ℕ) * minor t u := by
  simp [mu, u.2]

lemma sum_ind (f : ℕ → ℝ) (n : ℕ) :
    ∑ u : Fin (k + 1), f u * (if n = (u : ℕ) then 1 else 0) = if n < k + 1 then f n else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨n, h⟩]
    · simp
    · intro w _ hw
      have : n ≠ w := fun e => hw (Fin.ext e.symm)
      simp [this]
    · simp
  · refine Finset.sum_eq_zero fun u _ => ?_
    have : n ≠ u := by omega
    simp [this]

lemma lam_eq (t : Fin (k + 1) → (Fin k → ℝ)) (v : Fin (k + 2)) :
    lam t v = (-1 : ℝ) ^ ((v : ℕ) + 1) * Dv t v := by
  have h1 : ∑ u : Fin (k + 1), mu t u * (if (v : ℕ) = u + 1 then 1 else 0)
      = if (v : ℕ) = 0 then 0 else mu t ((v : ℕ) - 1) := by
    split_ifs with hv
    · refine Finset.sum_eq_zero fun u _ => ?_; simp [hv]
    · have := sum_ind (k := k) (fun n => mu t n) ((v : ℕ) - 1)
      have hc : ∀ u : Fin (k + 1), ((v : ℕ) = u + 1) = ((v : ℕ) - 1 = u) := fun u => by
        apply propext; omega
      simp_rw [hc]
      rw [this]
      split_ifs with h
      · rfl
      · simp [mu, h]
  have h2 : ∑ u : Fin (k + 1), mu t u * (if (v : ℕ) = u then 1 else 0) = mu t v := by
    rw [sum_ind (fun n => mu t n) v]
    split_ifs with h
    · rfl
    · simp [mu, h]
  have e1 : ∀ n, mu t n = (-1 : ℝ) ^ n * Mn t n := by
    intro n; unfold mu Mn; split_ifs <;> simp
  simp only [lam, mul_sub, Finset.sum_sub_distrib]
  simp_rw [mul_ite, mul_one, mul_zero] at h1 h2 ⊢
  rw [h1, h2, Dv, e1, e1]
  by_cases hv : (v : ℕ) = 0
  · simp [hv]
  · simp only [hv, if_false]
    obtain ⟨m, hm⟩ : ∃ m, (v : ℕ) = m + 1 := ⟨v - 1, by omega⟩
    rw [hm, Nat.add_sub_cancel]
    simp only [pow_succ]
    ring

lemma ind_succ (u : Fin (k + 1)) (v : Fin (k + 2)) : ((v : ℕ) = u + 1) = (v = u.succ) := by
  apply propext; rw [Fin.ext_iff, Fin.val_succ]

lemma ind_cast (u : Fin (k + 1)) (v : Fin (k + 2)) : ((v : ℕ) = u) = (v = u.castSucc) := by
  apply propext; rw [Fin.ext_iff, Fin.val_castSucc]

lemma lam_sum (t : Fin (k + 1) → (Fin k → ℝ)) : ∑ v, lam t v = 0 := by
  unfold lam
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun u _ => ?_
  rw [← Finset.mul_sum, Finset.sum_sub_distrib]
  simp_rw [ind_succ u, ind_cast u]
  rw [Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp

lemma lam_rel (t : Fin (k + 1) → (Fin k → ℝ)) : ∑ v, lam t v • pathPt t v = 0 := by
  unfold lam
  simp_rw [Finset.sum_smul, mul_smul]
  rw [Finset.sum_comm]
  have hs : ∀ u : Fin (k + 1), ∑ v : Fin (k + 2), (((if (v : ℕ) = u + 1 then (1 : ℝ) else 0)
      - (if (v : ℕ) = u then 1 else 0)) • pathPt t v) = t u := by
    intro u
    simp_rw [sub_smul, ite_smul, one_smul, zero_smul, ind_succ u, ind_cast u]
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq', if_pos (Finset.mem_univ _),
      if_pos (Finset.mem_univ _), pathPt_step]
  simp_rw [← Finset.smul_sum, hs, mu_fin]
  exact cramer t

lemma Mn_nonneg (t : Fin (k + 1) → (Fin k → ℝ)) (hM : ∀ i, 0 < minor t i) (n : ℕ) :
    0 ≤ Mn t n := by
  unfold Mn; split_ifs
  · exact (hM _).le
  · exact le_rfl

lemma Dv_pos (t : Fin (k + 1) → (Fin k → ℝ)) (hM : ∀ i, 0 < minor t i) (v : Fin (k + 2)) :
    0 < Dv t v := by
  unfold Dv
  by_cases hv : (v : ℕ) < k + 1
  · have : 0 < Mn t v := by unfold Mn; rw [dif_pos hv]; exact hM _
    have : 0 ≤ (if (v : ℕ) = 0 then 0 else Mn t ((v : ℕ) - 1)) := by
      split_ifs
      · exact le_rfl
      · exact Mn_nonneg t hM _
    linarith
  · have hv0 : (v : ℕ) ≠ 0 := by omega
    have : 0 < Mn t ((v : ℕ) - 1) := by unfold Mn; rw [dif_pos (by omega)]; exact hM _
    rw [if_neg hv0]
    linarith [Mn_nonneg t hM v]

/-- One step of the path. -/
lemma diff1 (t : Fin (k + 1) → (Fin k → ℝ)) (a b : Fin (k + 2)) (h : (b : ℕ) = a + 1) :
    pathPt t b - pathPt t a = t ⟨a, by omega⟩ := by
  have := pathPt_step t ⟨a, by omega⟩
  have hb : (⟨a, by omega⟩ : Fin (k + 1)).succ = b := Fin.ext (by simp [h])
  have ha : (⟨a, by omega⟩ : Fin (k + 1)).castSucc = a := Fin.ext (by simp)
  rw [hb, ha] at this
  exact this

/-- Two steps of the path. -/
lemma diff2 (t : Fin (k + 1) → (Fin k → ℝ)) (a b : Fin (k + 2)) (h : (b : ℕ) = a + 2) :
    pathPt t b - pathPt t a = t ⟨a, by omega⟩ + t ⟨a + 1, by omega⟩ := by
  have := diff1 t a ⟨a + 1, by omega⟩ rfl
  have h2 := diff1 t ⟨a + 1, by omega⟩ b (by simp [h])
  rw [← this, ← h2]
  abel

/-- The consecutive differences of the points other than `p_v`. -/
noncomputable def Cv (t : Fin (k + 1) → (Fin k → ℝ)) (v : Fin (k + 2)) :
    Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun j m => pathPt t (v.succAbove m.succ) j - pathPt t (v.succAbove m.castSucc) j

lemma Cv_col (t : Fin (k + 1) → (Fin k → ℝ)) (v : Fin (k + 2)) (m : Fin k) (j : Fin k) :
    Cv t v j m = if (m : ℕ) + 1 < v then t ⟨m, by omega⟩ j
      else if (m : ℕ) + 1 = v then t ⟨m, by omega⟩ j + t ⟨m + 1, by omega⟩ j
      else t ⟨m + 1, by omega⟩ j := by
  have ha := val_succAbove v m.castSucc
  have hb := val_succAbove v m.succ
  simp only [Fin.val_castSucc, Fin.val_succ] at ha hb
  unfold Cv
  simp only [Matrix.of_apply]
  rw [← Pi.sub_apply]
  split_ifs with h1 h2
  · rw [diff1 t _ _ (by rw [ha, hb]; split_ifs <;> omega)]
    congr 2
    all_goals (try simp only [ha]); all_goals (try split_ifs); all_goals omega
  · rw [diff2 t _ _ (by rw [ha, hb]; split_ifs <;> omega), Pi.add_apply]
    congr 3
    all_goals (try simp only [ha]); all_goals (try split_ifs); all_goals omega
  · rw [diff1 t _ _ (by rw [ha, hb]; split_ifs <;> omega)]
    congr 2
    all_goals (try simp only [ha]); all_goals (try split_ifs); all_goals omega

/-- The matrix of the minor omitting `tᵢ`. -/
noncomputable def Mat (t : Fin (k + 1) → (Fin k → ℝ)) (i : Fin (k + 1)) :
    Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun j m => t (i.succAbove m) j

lemma t_eq (t : Fin (k + 1) → (Fin k → ℝ)) {a b : Fin (k + 1)} (h : (a : ℕ) = b) (j : Fin k) :
    t a j = t b j := by rw [Fin.ext h]

/-- **The determinant of the simplex without `p_v` is `D_v`.** -/
theorem det_Cv (t : Fin (k + 1) → (Fin k → ℝ)) (v : Fin (k + 2)) : (Cv t v).det = Dv t v := by
  by_cases h0 : (v : ℕ) = 0
  · have hC : Cv t v = Mat t 0 := by
      ext j m
      rw [Cv_col, if_neg (by omega), if_neg (by omega)]
      simp only [Mat, Matrix.of_apply]
      exact t_eq t (by rw [val_succAbove]; simp) j
    rw [hC, Dv, if_pos h0, zero_add, h0]
    simp [Mn, Mat, minor]
  by_cases hl : (v : ℕ) = k + 1
  · have hC : Cv t v = Mat t (Fin.last k) := by
      ext j m
      rw [Cv_col, if_pos (by omega)]
      simp only [Mat, Matrix.of_apply]
      exact t_eq t (by rw [val_succAbove]; simp <;> omega) j
    rw [hC, Dv, if_neg h0, hl]
    simp only [Mn, Nat.add_sub_cancel, lt_add_iff_pos_right, Nat.lt_irrefl, dite_false,
      add_zero]
    rw [dif_pos (by omega)]
    rfl
  · set i : Fin (k + 1) := ⟨v, by omega⟩
    set i' : Fin (k + 1) := ⟨(v : ℕ) - 1, by omega⟩
    set m0 : Fin k := ⟨(v : ℕ) - 1, by omega⟩
    have hm0 : (m0 : ℕ) = (v : ℕ) - 1 := rfl
    have hi : (i : ℕ) = v := rfl
    have hi' : (i' : ℕ) = (v : ℕ) - 1 := rfl
    have hC : Cv t v = (Mat t i).updateCol m0 (t i' + t i) := by
      ext j m
      rw [Cv_col, Matrix.updateCol_apply]
      simp only [Mat, Matrix.of_apply, Pi.add_apply]
      by_cases hm : m = m0
      · have hmv : (m : ℕ) + 1 = v := by rw [hm, hm0]; omega
        rw [if_pos hm, if_neg (by omega), if_pos hmv]
        exact congrArg₂ (· + ·) (t_eq t (by simp only [Fin.val_mk, hi']; omega) j)
          (t_eq t (by simp only [Fin.val_mk, hi]; omega) j)
      · have hmv : (m : ℕ) ≠ (v : ℕ) - 1 := fun e => hm (Fin.ext (by rw [hm0, e]))
        rw [if_neg hm]
        have hs := val_succAbove i m
        rw [hi] at hs
        split_ifs with h1 h2
        · exact t_eq t (by simp only [Fin.val_mk]; rw [hs, if_pos (by omega)]) j
        · exfalso; omega
        · exact t_eq t (by simp only [Fin.val_mk]; rw [hs, if_neg (by omega)]) j
    have h1 : (Mat t i).updateCol m0 (t i') = Mat t i := by
      conv_rhs => rw [← Matrix.updateCol_eq_self (Mat t i) m0]
      congr 1
      funext j
      simp only [Mat, Matrix.of_apply]
      have hs := val_succAbove i m0
      rw [hi, hm0, if_pos (by omega)] at hs
      exact t_eq t (by rw [hs, hi']) j
    have h2 : (Mat t i).updateCol m0 (t i) = Mat t i' := by
      ext j m
      rw [Matrix.updateCol_apply]
      simp only [Mat, Matrix.of_apply]
      have hs' := val_succAbove i' m
      rw [hi'] at hs'
      by_cases h : m = m0
      · rw [if_pos h]
        have : (m : ℕ) = (v : ℕ) - 1 := by rw [h, hm0]
        exact t_eq t (by rw [hs', if_neg (by omega), hi]; omega) j
      · rw [if_neg h]
        have hmv : (m : ℕ) ≠ (v : ℕ) - 1 := fun e => h (Fin.ext (by rw [hm0, e]))
        have hs := val_succAbove i m
        rw [hi] at hs
        exact t_eq t (by rw [hs, hs']; split_ifs <;> omega) j
    rw [hC, Matrix.det_updateCol_add, h1, h2, Dv, if_neg h0]
    simp only [Mn]
    rw [dif_pos (by omega), dif_pos (by omega)]
    simp only [minor, Mat]
    ring

lemma Mn_fin (t : Fin (k + 1) → (Fin k → ℝ)) (i : Fin (k + 1)) : Mn t i = minor t i := by
  simp [Mn, i.2]

lemma sum_Mn (t : Fin (k + 1) → (Fin k → ℝ)) :
    ∑ v : Fin (k + 2), Mn t v = ∑ i, minor t i := by
  rw [Fin.sum_univ_eq_sum_range (fun n => Mn t n), Finset.sum_range_succ]
  have : Mn t (k + 1) = 0 := by simp [Mn]
  rw [this, add_zero, ← Fin.sum_univ_eq_sum_range (fun n => Mn t n)]
  exact Finset.sum_congr rfl fun i _ => Mn_fin t i

lemma sum_Dv (t : Fin (k + 1) → (Fin k → ℝ)) :
    ∑ v, Dv t v = 2 * ∑ i, minor t i := by
  unfold Dv
  rw [Finset.sum_add_distrib, sum_Mn, Fin.sum_univ_succ]
  simp only [Fin.val_zero, if_pos, Fin.val_succ, Nat.add_sub_cancel, Nat.succ_ne_zero, if_false,
    zero_add, ite_true]
  simp_rw [Mn_fin]
  ring

lemma abs_lam (t : Fin (k + 1) → (Fin k → ℝ)) (hM : ∀ i, 0 < minor t i) (v : Fin (k + 2)) :
    (0 < lam t v → lam t v = Dv t v) ∧ (¬ 0 < lam t v → lam t v = -Dv t v) := by
  rw [lam_eq]
  have hD := Dv_pos t hM v
  rcases neg_one_pow_eq_or ℝ ((v : ℕ) + 1) with h | h <;> rw [h]
  · exact ⟨fun _ => one_mul _, fun h' => absurd (by linarith) h'⟩
  · exact ⟨fun h' => absurd h' (by linarith), fun _ => by ring⟩

/-- Every affine relation of the path points is a multiple of `λ`. -/
lemma path_uniq (t : Fin (k + 1) → (Fin k → ℝ)) (hM : ∀ i, 0 < minor t i) :
    ∀ ρ : Fin (k + 2) → ℝ, ∑ i, ρ i = 0 → ∑ i, ρ i • pathPt t i = 0 →
      ∃ c : ℝ, ρ = c • lam t := by
  have hlam0 : lam t 0 ≠ 0 := by
    rw [lam_eq]; have := Dv_pos t hM 0; simp only [Fin.val_zero]; norm_num; exact this.ne'
  have hdet : (Cv t 0).det ≠ 0 := by rw [det_Cv]; exact (Dv_pos t hM 0).ne'
  exact uniq_of_indep (pathPt t) (lam t) (lam_sum t) (lam_rel t) 0 hlam0
    (fun ρ hs hr => chain_indep (pathPt t ∘ (0 : Fin (k + 2)).succAbove) (Cv t 0)
      (fun m j => rfl) hdet ρ hs hr)

/-- **The hull volume of the alternating path.** -/
theorem path_volume (t : Fin (k + 1) → (Fin k → ℝ)) (hM : ∀ i, 0 < minor t i) :
    volume (convexHull ℝ (range (pathPt t)))
      = ENNReal.ofReal ((∑ i, minor t i) / k.factorial) := by
  have hpos : ∃ v, 0 < lam t v := by
    refine ⟨⟨1, by omega⟩, ?_⟩
    rw [lam_eq]
    have := Dv_pos t hM ⟨1, by omega⟩
    simp only [Fin.val_mk]; norm_num; exact this
  have hdet : ∀ v, (Cv t v).det ≠ 0 := fun v => by rw [det_Cv]; exact (Dv_pos t hM v).ne'
  have hlam0 : lam t 0 ≠ 0 := by
    rw [lam_eq]; have := Dv_pos t hM 0; simp only [Fin.val_zero]; norm_num; exact this.ne'
  have huniq := uniq_of_indep (pathPt t) (lam t) (lam_sum t) (lam_rel t) 0 hlam0
    (fun ρ hs hr => chain_indep (pathPt t ∘ (0 : Fin (k + 2)).succAbove) (Cv t 0)
      (fun m j => rfl) (hdet 0) ρ hs hr)
  rw [circuit_volume (pathPt t) (lam t) (lam_sum t) (lam_rel t) hpos huniq]
  have hvol : ∀ v, volume (simp' (pathPt t) v) = ENNReal.ofReal (Dv t v / k.factorial) := by
    intro v
    rw [simp', volume_chain (pathPt t ∘ v.succAbove) (Cv t v) (fun m j => rfl), det_Cv,
      abs_of_pos (Dv_pos t hM v)]
  simp_rw [hvol]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun v _ => div_nonneg (Dv_pos t hM v).le (by positivity)),
    ← Finset.sum_div]
  congr 2
  set P := Finset.univ.filter (fun v => 0 < lam t v)
  have h1 := lam_sum t
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v => 0 < lam t v)] at h1
  have h2 := sum_Dv t
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v => 0 < lam t v)] at h2
  have e1 : ∑ v ∈ P, lam t v = ∑ v ∈ P, Dv t v :=
    Finset.sum_congr rfl fun v hv => (abs_lam t hM v).1 (Finset.mem_filter.mp hv).2
  have e2 : ∑ v ∈ Finset.univ.filter (fun v => ¬ 0 < lam t v), lam t v
      = -∑ v ∈ Finset.univ.filter (fun v => ¬ 0 < lam t v), Dv t v := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun v hv => (abs_lam t hM v).2 (Finset.mem_filter.mp hv).2
  rw [e1, e2] at h1
  linarith

/-! ### The star -/

/-- The directions of the star, `sᵢ = (−1)ⁱ tᵢ`. -/
noncomputable def starDir (t : Fin (k + 1) → (Fin k → ℝ)) (i : Fin (k + 1)) : Fin k → ℝ :=
  ((-1 : ℝ) ^ (i : ℕ)) • t i

/-- The points of the star: the centre `0` and the far ends `sᵢ`. -/
noncomputable def starPt (t : Fin (k + 1) → (Fin k → ℝ)) : Fin (k + 2) → (Fin k → ℝ) :=
  Fin.cons 0 (starDir t)

/-- The affine relation of the star. -/
noncomputable def starLam (t : Fin (k + 1) → (Fin k → ℝ)) : Fin (k + 2) → ℝ :=
  Fin.cons (-∑ i, minor t i) (minor t)

lemma starLam_sum (t : Fin (k + 1) → (Fin k → ℝ)) : ∑ v, starLam t v = 0 := by
  rw [Fin.sum_univ_succ]; simp [starLam]

lemma starLam_rel (t : Fin (k + 1) → (Fin k → ℝ)) : ∑ v, starLam t v • starPt t v = 0 := by
  rw [Fin.sum_univ_succ]
  simp only [starLam, starPt, Fin.cons_zero, Fin.cons_succ, smul_zero, zero_add, starDir,
    smul_smul]
  rw [← cramer t]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_comm]

/-- The edge matrix of the cone over the facet without `sᵢ`. -/
noncomputable def starV (t : Fin (k + 1) → (Fin k → ℝ)) (i : Fin (k + 1)) :
    Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun j m => (-1 : ℝ) ^ ((i.succAbove m : Fin (k + 1)) : ℕ) * t (i.succAbove m) j

lemma abs_det_starV (t : Fin (k + 1) → (Fin k → ℝ)) (i : Fin (k + 1)) :
    |(starV t i).det| = |minor t i| := by
  have h := Matrix.det_mul_row (fun m => (-1 : ℝ) ^ ((i.succAbove m : Fin (k + 1)) : ℕ))
    (Matrix.of fun j m => t (i.succAbove m) j)
  simp only [Matrix.of_apply] at h
  rw [starV, h, minor, abs_mul, Finset.abs_prod]
  simp

lemma starPt_succAbove (t : Fin (k + 1) → (Fin k → ℝ)) (i : Fin (k + 1)) :
    range (starPt t ∘ i.succ.succAbove) = simplexV 0 (starV t i) := by
  ext y
  simp only [simplexV, mem_insert_iff, mem_range, Function.comp_apply, zero_add]
  constructor
  · rintro ⟨a, rfl⟩
    induction a using Fin.cases with
    | zero => left; simp [starPt, Fin.succ_succAbove_zero]
    | succ m =>
      right; refine ⟨m, ?_⟩
      rw [Fin.succ_succAbove_succ]
      funext j; simp [starPt, starV, starDir]
  · rintro (rfl | ⟨m, rfl⟩)
    · exact ⟨0, by simp [starPt, Fin.succ_succAbove_zero]⟩
    · refine ⟨m.succ, ?_⟩
      rw [Fin.succ_succAbove_succ]
      funext j; simp [starPt, starV, starDir]

/-- **The hull volume of the star.** -/
theorem star_volume (t : Fin (k + 1) → (Fin k → ℝ)) (hM : ∀ i, 0 < minor t i) :
    volume (convexHull ℝ (range (starPt t)))
      = ENNReal.ofReal ((∑ i, minor t i) / k.factorial) := by
  have hpos : ∃ v, 0 < starLam t v := ⟨(0 : Fin (k + 1)).succ, by simp [starLam, hM 0]⟩
  have hdet : ∀ i, (starV t i).det ≠ 0 := fun i h => by
    have := abs_det_starV t i
    rw [h, abs_zero, abs_of_pos (hM i)] at this
    exact (hM i).ne' this.symm
  have hlam0 : starLam t (0 : Fin (k + 1)).succ ≠ 0 := by simp [starLam, (hM 0).ne']
  have huniq := uniq_of_indep (starPt t) (starLam t) (starLam_sum t) (starLam_rel t) _ hlam0
    (fun ρ hs hr => simplex_indep (starPt t ∘ (0 : Fin (k + 1)).succ.succAbove) (starV t 0)
      (fun m => by
        have h1 := starPt_succAbove t 0
        have hm : (starPt t ∘ (0 : Fin (k + 1)).succ.succAbove) m.succ ∈ simplexV 0 (starV t 0) :=
          h1 ▸ mem_range_self _
        simp only [Function.comp_apply, Fin.succ_succAbove_succ, Fin.succ_succAbove_zero]
        funext j
        simp [starPt, starV, starDir])
      (hdet 0) ρ hs hr)
  rw [circuit_volume (starPt t) (starLam t) (starLam_sum t) (starLam_rel t) hpos huniq]
  have hvol : ∀ i : Fin (k + 1), volume (simp' (starPt t) i.succ)
      = ENNReal.ofReal (minor t i / k.factorial) := by
    intro i
    rw [simp', starPt_succAbove, volume_simplex, abs_det_starV, abs_of_pos (hM i)]
  rw [Finset.sum_filter, Fin.sum_univ_succ]
  have hneg : ¬ 0 < starLam t 0 := by
    simp only [starLam, Fin.cons_zero, not_lt, neg_nonpos]
    exact Finset.sum_nonneg fun i _ => (hM i).le
  rw [if_neg hneg, zero_add]
  simp_rw [show ∀ i : Fin (k + 1), starLam t i.succ = minor t i from fun i => rfl, hM,
    if_true, hvol]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => div_nonneg (hM i).le (by positivity)),
    ← Finset.sum_div]

/-! ### The segments -/

/-- The segments of the path. -/
noncomputable def pathSeg (t : Fin (k + 1) → (Fin k → ℝ)) (u : Fin (k + 1)) : Set (Fin k → ℝ) :=
  segment ℝ (pathPt t u.castSucc) (pathPt t u.succ)

/-- The segments of the star. -/
noncomputable def starSeg (t : Fin (k + 1) → (Fin k → ℝ)) (i : Fin (k + 1)) : Set (Fin k → ℝ) :=
  segment ℝ 0 (starDir t i)

/-- The path segment `u` runs from `p_u` to `p_u + t_u`, and the star segment `i` from `0` to
`±tᵢ`; so the two systems consist of the same segments up to translation and reversal. -/
lemma seg_shapes (t : Fin (k + 1) → (Fin k → ℝ)) (u : Fin (k + 1)) :
    pathPt t u.succ = pathPt t u.castSucc + t u ∧
      (starDir t u = t u ∨ starDir t u = -t u) := by
  refine ⟨by rw [← pathPt_step t u]; abel, ?_⟩
  rcases neg_one_pow_eq_or ℝ (u : ℕ) with h | h
  · left; simp [starDir, h]
  · right; simp [starDir, h]

lemma hull_union_seg {ι : Type*} [Fintype ι] (a b : ι → (Fin k → ℝ)) :
    convexHull ℝ (⋃ i, segment ℝ (a i) (b i)) = convexHull ℝ (range a ∪ range b) := by
  apply le_antisymm
  · refine convexHull_min (iUnion_subset fun i => ?_) (convex_convexHull ℝ _)
    exact (convex_convexHull ℝ _).segment_subset
      (subset_convexHull ℝ _ (Or.inl (mem_range_self i)))
      (subset_convexHull ℝ _ (Or.inr (mem_range_self i)))
  · refine convexHull_mono (union_subset ?_ ?_)
    · rintro _ ⟨i, rfl⟩; exact mem_iUnion.mpr ⟨i, left_mem_segment ℝ _ _⟩
    · rintro _ ⟨i, rfl⟩; exact mem_iUnion.mpr ⟨i, right_mem_segment ℝ _ _⟩

/-- The hull of the path is the hull of its vertices. -/
theorem path_hull_eq (t : Fin (k + 1) → (Fin k → ℝ)) :
    convexHull ℝ (⋃ u, pathSeg t u) = convexHull ℝ (range (pathPt t)) := by
  simp only [pathSeg]
  rw [hull_union_seg]
  congr 1
  apply le_antisymm
  · exact union_subset (range_comp_subset_range Fin.castSucc (pathPt t))
      (range_comp_subset_range Fin.succ (pathPt t))
  · rintro _ ⟨v, rfl⟩
    induction v using Fin.cases with
    | zero => exact Or.inl ⟨0, rfl⟩
    | succ u => exact Or.inr ⟨u, rfl⟩

/-- The hull of the star is the hull of its points. -/
theorem star_hull_eq (t : Fin (k + 1) → (Fin k → ℝ)) :
    convexHull ℝ (⋃ i, starSeg t i) = convexHull ℝ (range (starPt t)) := by
  simp only [starSeg]
  rw [hull_union_seg]
  congr 1
  ext y
  simp only [mem_union, mem_range, starPt]
  constructor
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨0, by simp⟩
    · exact ⟨i.succ, by simp⟩
  · rintro ⟨v, rfl⟩
    induction v using Fin.cases with
    | zero => exact Or.inl ⟨0, by simp⟩
    | succ i => exact Or.inr ⟨i, by simp⟩

/-- **The centre of the star lies on every segment.** -/
theorem star_center (t : Fin (k + 1) → (Fin k → ℝ)) (i : Fin (k + 1)) : (0 : Fin k → ℝ) ∈ starSeg t i :=
  left_mem_segment ℝ _ _

lemma sum_single_smul {n : ℕ} (i : Fin n) (c : ℝ) (f : Fin n → (Fin k → ℝ)) :
    ∑ v, (Pi.single i c : Fin n → ℝ) v • f v = c • f i := by
  rw [Finset.sum_eq_single i (fun v _ hv => by simp [Pi.single_apply, hv]) (by simp)]
  simp

lemma lam_mul_neg (t : Fin (k + 1) → (Fin k → ℝ)) (hM : ∀ i, 0 < minor t i) (a : Fin (k + 1)) :
    lam t a.castSucc * lam t a.succ < 0 := by
  rw [lam_eq, lam_eq]
  have h1 := Dv_pos t hM a.castSucc
  have h2 := Dv_pos t hM a.succ
  simp only [Fin.val_castSucc, Fin.val_succ]
  rcases neg_one_pow_eq_or ℝ ((a : ℕ) + 1) with h | h
  · rw [pow_succ _ ((a : ℕ) + 1), h]; nlinarith
  · rw [pow_succ _ ((a : ℕ) + 1), h]; nlinarith

/-- **Segments of the path that are not consecutive are disjoint.** So no point of the path lies
on three of its segments, while the centre of the star lies on all of them. -/
theorem path_disjoint (t : Fin (k + 1) → (Fin k → ℝ)) (hM : ∀ i, 0 < minor t i)
    (a c : Fin (k + 1)) (hac : (a : ℕ) + 2 ≤ c) : Disjoint (pathSeg t a) (pathSeg t c) := by
  rw [Set.disjoint_left]
  intro x hxa hxc
  obtain ⟨α0, α1, hα0, hα1, hαs, hx1⟩ := hxa
  obtain ⟨γ0, γ1, hγ0, hγ1, hγs, hx2⟩ := hxc
  set ρ : Fin (k + 2) → ℝ := Pi.single a.castSucc α0 + Pi.single a.succ α1
    - Pi.single c.castSucc γ0 - Pi.single c.succ γ1
  have hne : ∀ (u w : Fin (k + 2)), (u : ℕ) ≠ w → u ≠ w := fun u w h e => h (by rw [e])
  have n1 : a.castSucc ≠ c.castSucc := hne _ _ (by simp; omega)
  have n2 : a.castSucc ≠ c.succ := hne _ _ (by simp; omega)
  have n3 : a.succ ≠ c.castSucc := hne _ _ (by simp; omega)
  have n4 : a.succ ≠ c.succ := hne _ _ (by simp; omega)
  have n5 : a.castSucc ≠ a.succ := hne _ _ (by simp)
  have hsum : ∑ v, ρ v = 0 := by
    simp only [ρ, Pi.add_apply, Pi.sub_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_pi_single', Finset.mem_univ, if_true]
    linarith
  have hrel : ∑ v, ρ v • pathPt t v = 0 := by
    simp only [ρ, Pi.add_apply, Pi.sub_apply, add_smul, sub_smul, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, sum_single_smul]
    rw [hx1, ← hx2]; abel
  obtain ⟨s, hs⟩ := path_uniq t hM ρ hsum hrel
  have e0 := congrFun hs a.castSucc
  have e1 := congrFun hs a.succ
  simp only [ρ, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
    Pi.single_eq_of_ne n5, Pi.single_eq_of_ne n5.symm, Pi.single_eq_of_ne n1,
    Pi.single_eq_of_ne n2, Pi.single_eq_of_ne n3, Pi.single_eq_of_ne n4] at e0 e1
  have hneg := lam_mul_neg t hM a
  have hprod : α0 * α1 = s * s * (lam t a.castSucc * lam t a.succ) := by
    have e0' : α0 = s * lam t a.castSucc := by linarith
    have e1' : α1 = s * lam t a.succ := by linarith
    rw [e0', e1']; ring
  have hs0 : s * s = 0 := by
    have : 0 ≤ α0 * α1 := mul_nonneg hα0 hα1
    nlinarith [mul_self_nonneg s]
  have : s = 0 := by nlinarith [mul_self_nonneg s]
  rw [this] at e0 e1
  linarith

/-- **Item 12 in every dimension.** For vectors `t₀, …, t_k` in `ℝ^k` with every ordered minor
positive, the alternating path with segments `[p_u, p_u + t_u]` and the star with segments
`[0, ±tᵢ]` have hulls of the same volume `(M₀ + ⋯ + M_k) / k!`, the centre of the star lies on
all of its segments, and no two segments of the path that are not consecutive meet. -/
theorem item12_general (t : Fin (k + 1) → (Fin k → ℝ)) (hM : ∀ i, 0 < minor t i) :
    volume (convexHull ℝ (⋃ u, pathSeg t u)) = ENNReal.ofReal ((∑ i, minor t i) / k.factorial) ∧
    volume (convexHull ℝ (⋃ i, starSeg t i)) = ENNReal.ofReal ((∑ i, minor t i) / k.factorial) ∧
    (∀ i, (0 : Fin k → ℝ) ∈ starSeg t i) ∧
    (∀ a c : Fin (k + 1), (a : ℕ) + 2 ≤ c → Disjoint (pathSeg t a) (pathSeg t c)) :=
  ⟨by rw [path_hull_eq, path_volume t hM], by rw [star_hull_eq, star_volume t hM],
    star_center t, path_disjoint t hM⟩

end DiscreteGeometry.Dim
