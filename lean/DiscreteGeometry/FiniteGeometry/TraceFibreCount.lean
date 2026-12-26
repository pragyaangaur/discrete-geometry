import FiniteGeometry.TraceCapsets
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

namespace FiniteGeometry.PuncturedParabolas

open Polynomial

variable {F : Type*} [Field F] [CharP F 3] [Fintype F] [DecidableEq F]

theorem trace_sign_power (h : ℕ) (hc : Fintype.card F = 3^h * 3^h)
    (b : F) : quadraticChar F b = (-1 : ℤ)^h ↔
    (b^(3^h-1))^((3^h+1)/2) = (-1 : F)^h := by
  have hne : ringChar F ≠ 2 := by rw [ringChar.eq F 3]; decide
  have H := quadraticChar_eq_pow_of_char_ne_two' hne b
  rw [hc, trace_exponent_identity, pow_mul] at H
  rw [← H]
  have Hcast : (Int.cast ((-1 : ℤ)^h) : F) = (-1:F)^h := by push_cast; rfl
  rw [← Hcast]
  constructor
  · intro hb
    exact congrArg (fun n : ℤ => (n:F)) hb
  · intro hb
    by_cases hz : b = 0
    · subst b
      rw [quadraticChar_zero, Int.cast_zero] at hb
      rw [Hcast] at hb
      exact ((pow_ne_zero h (neg_ne_zero.mpr one_ne_zero)) hb.symm).elim
    rcases quadraticChar_dichotomy hz with ha | ha <;>
      rcases neg_one_pow_eq_or ℤ h with hs | hs <;> rw [ha,hs] <;>
      rw [ha,hs] at hb <;> norm_num at hb ⊢
    all_goals
      have hneg := Ring.neg_one_ne_one_of_char_ne_two (R := F) hne
      first | exact (hneg hb).elim | exact (hneg hb.symm).elim

theorem trace_root_not_neg_one (h : ℕ) (t : F)
    (ht : t^((3^h+1)/2) = (-1:F)^h) : t ≠ -1 := by
  intro H
  subst t
  rw [neg_one_pow_eq_pow_mod_two, trace_exponent_parity,
    ← neg_one_pow_eq_pow_mod_two, pow_succ] at ht
  have hn : (-1:F)^h ≠ 0 := pow_ne_zero h (neg_ne_zero.mpr one_ne_zero)
  have H := mul_left_cancel₀ hn (show (-1:F)^h * (-1) = (-1:F)^h * 1 by simpa using ht)
  exact (Ring.neg_one_ne_one_of_char_ne_two (R := F) (by rw [ringChar.eq F 3]; decide)) H

noncomputable def trace_parameter_equiv (h : ℕ) (hc : Fintype.card F = 3^h * 3^h)
    (e : F) (he : e ≠ 0) (hef : e^(3^h)=e) :
    {b : F // b+b^(3^h)=e ∧ quadraticChar F b = (-1:ℤ)^h} ≃
      {t : F // t^((3^h+1)/2)=(-1:F)^h} := by
  have hpos : 0 < 3^h := by positivity
  have hodd : 3^h % 2 = 1 := by simp [Nat.pow_mod]
  have h2 : 2*((3^h+1)/2)=3^h+1 := by omega
  have hp (t : F) (ht : t^((3^h+1)/2)=(-1:F)^h) : t^(3^h+1)=1 := by
    rw [← h2, mul_comm, pow_mul, ht, ← pow_mul, mul_comm, pow_mul]
    norm_num
  have ht0 (t : F) (ht : t^((3^h+1)/2)=(-1:F)^h) : t ≠ 0 := by
    intro H
    subst t
    rw [zero_pow (by omega : (3^h+1)/2 ≠ 0)] at ht
    exact (pow_ne_zero h (neg_ne_zero.mpr one_ne_zero)) ht.symm
  have hsum (t : F) (ht : t^((3^h+1)/2)=(-1:F)^h) : 1+t ≠ 0 := by
    intro H
    apply trace_root_not_neg_one h t ht
    linear_combination H
  have htr (t : F) (ht : t^((3^h+1)/2)=(-1:F)^h) :
      (e/(1+t))^(3^h) = t*(e/(1+t)) := by
    rw [div_pow, hef, add_pow_char_pow 1 t 3 h, one_pow]
    have ht1 := hp t ht
    rw [pow_succ] at ht1
    apply (div_eq_iff ?_).2
    · have Ht : 1+t = t*(1+t^(3^h)) := by linear_combination -ht1
      calc
        e = (1+t)*(e/(1+t)) := by field_simp [hsum t ht]
        _ = (t*(1+t^(3^h)))*(e/(1+t)) := congrArg (fun a : F => a*(e/(1+t))) Ht
        _ = t*(e/(1+t))*(1+t^(3^h)) := by ring
    · intro H
      apply hsum t ht
      linear_combination t*H - ht1
  refine
    { toFun := fun b => ⟨b.1^(3^h-1), (trace_sign_power h hc b.1).mp b.2.2⟩
      invFun := fun t => ⟨e/(1+t.1), ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · have hval := htr t.1 t.2
    have hb := div_ne_zero he (hsum t.1 t.2)
    have H : (e/(1+t.1))^(3^h-1)=t.1 := by
      apply mul_right_cancel₀ hb
      rw [← pow_succ, Nat.sub_add_cancel (by omega), hval]
    refine ⟨?_, (trace_sign_power h hc _).mpr ?_⟩
    · rw [hval]
      field_simp [hsum t.1 t.2]
    · rw [H]
      exact t.2
  · rintro ⟨b,hb,hs⟩
    apply Subtype.ext
    change e/(1+b^(3^h-1)) = b
    have H : b^(3^h-1)*b = b^(3^h) := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    apply (div_eq_iff ?_).2
    · linear_combination -hb - H
    · exact hsum _ ((trace_sign_power h hc _).mp hs)
  · intro t
    apply Subtype.ext
    change (e/(1+t.1))^(3^h-1)=t.1
    apply mul_right_cancel₀ (div_ne_zero he (hsum t.1 t.2))
    rw [← pow_succ, Nat.sub_add_cancel (by omega), htr t.1 t.2]


theorem trace_root_card (h : ℕ) (hh : 0 < h)
    (hc : Fintype.card F = 3^h * 3^h) :
    Fintype.card {t : F // t^((3^h+1)/2)=(-1:F)^h} = (3^h+1)/2 := by
  let k := (3^h+1)/2
  have hr : 1 < 3^h := one_lt_pow₀ (by decide : 1 < (3:ℕ)) hh.ne'
  have hodd : 3^h % 2 = 1 := by simp [Nat.pow_mod]
  have hk : 0 < k := by dsimp [k]; omega
  have hk2 : 2*k=3^h+1 := by dsimp [k]; omega
  have hprod : Fintype.card F - 1 = (3^h-1)*(2*k) := by
    rw [hc,hk2]
    have H : (3^h-1)+1=3^h := by omega
    have H' : (3^h-1)*(3^h+1)+1=3^h*3^h := by
      conv_rhs => rw [← H]
      conv_lhs => rw [← H]
      simp only [Nat.add_sub_cancel]
      ring
    omega
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Fˣ)
  have hg' : IsPrimitiveRoot (g:F) (Fintype.card F-1) := by
    rw [IsPrimitiveRoot.coe_units_iff, IsPrimitiveRoot.iff_orderOf, hg, Nat.card_eq_fintype_card, Fintype.card_units]
  have hgpos : 0 < Fintype.card F-1 := by rw [hprod]; exact Nat.mul_pos (by omega) (by omega)
  let z : F := (g:F)^(3^h-1)
  have hz : IsPrimitiveRoot z (2*k) := hg'.pow hgpos hprod
  have hz' : IsPrimitiveRoot (z^2) k := hz.pow (by positivity) rfl
  have hzsign : z^k = -1 := by
    have hs : (z^k)^2=1 := by rw [←pow_mul,mul_comm,hz.pow_eq_one]
    exact (sq_eq_one_iff.mp hs).resolve_left (hz.pow_ne_one_of_pos_of_lt hk.ne' (by omega))
  have hex : ∃ t : F, t^k=(-1:F)^h := ⟨z^h, by rw [←pow_mul,mul_comm,pow_mul,hzsign]⟩
  have hcard := hz'.card_nthRoots ((-1:F)^h)
  rw [if_pos hex] at hcard
  have hnodup := hz'.nthRoots_nodup (pow_ne_zero h (neg_ne_zero.mpr (one_ne_zero : (1:F)≠0)))
  change Fintype.card {t : F // t^k=(-1:F)^h}=k
  rw [Fintype.card_subtype]
  have H : Finset.univ.filter (fun t : F => t^k=(-1:F)^h) = nthRootsFinset k ((-1:F)^h) := by
    ext t
    simp [mem_nthRootsFinset hk]
  rw [H,nthRootsFinset_def, Multiset.toFinset_card_of_nodup hnodup,hcard]

theorem admissible_trace_card (h : ℕ) (hh : 0 < h)
    (hc : Fintype.card F = 3^h * 3^h)
    (e : F) (he : e ≠ 0) (hef : e^(3^h)=e) :
    Fintype.card {b : F // b+b^(3^h)=e ∧ quadraticChar F b = (-1:ℤ)^h}
      = (3^h+1)/2 := by
  rw [Fintype.card_congr (trace_parameter_equiv h hc e he hef), trace_root_card h hh hc]

end FiniteGeometry.PuncturedParabolas
