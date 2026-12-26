import FiniteGeometry.PuncturedParabolas
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

namespace FiniteGeometry.PuncturedParabolas

variable {F : Type*} [Field F]


theorem trace_fibre_nonzero (h : ℕ) (e : F) (he : e ≠ 0)
    (b : F) (hb : b + b^(3^h) = e) : b ≠ 0 := by
  intro hz
  subst b
  simp at hb
  exact he hb.symm

variable [CharP F 3]

theorem trace_fibre_pair (h : ℕ) (e : F) (he : e ≠ 0)
    (b c : F) (hb : b+b^(3^h)=e) (hc : c+c^(3^h)=e) : b+c ≠ 0 := by
  intro hz
  have H : (b+c)+(b+c)^(3^h)=e+e := by
    rw [add_pow_char_pow b c 3 h]
    linear_combination hb+hc
  rw [hz, zero_pow (pow_ne_zero h (by decide : (3:ℕ) ≠ 0)), add_zero] at H
  have h3 : (3:F)=0 := CharP.cast_eq_zero F 3
  apply he
  linear_combination H + e*h3

theorem trace_fibre_triple (h : ℕ) (e b c d : F)
    (hb : b+b^(3^h)=e) (hc : c+c^(3^h)=e) (hd : d+d^(3^h)=e) :
    (b+c+d)^(3^h) = -(b+c+d) := by
  rw [add_pow_char_pow (b+c) d 3 h,add_pow_char_pow b c 3 h]
  have h3 : (3:F)=0 := CharP.cast_eq_zero F 3
  linear_combination hb+hc+hd+e*h3


variable [Fintype F] [DecidableEq F]

theorem trace_exponent_identity (h : ℕ) :
    (3^h * 3^h) / 2 = (3^h-1)*((3^h+1)/2) := by
  have ho : 3^h % 2 = 1 := by simp [Nat.pow_mod]
  have he : 3^h = 2*(3^h/2)+1 := by omega
  have H : (3^h * 3^h) = 2*((3^h-1)*((3^h+1)/2))+1 := by
    conv_lhs => rw [he]
    have h1 : 3^h-1 = 2*(3^h/2) := by omega
    have h2 : (3^h+1)/2 = 3^h/2+1 := by omega
    rw [h1,h2]
    ring
  omega

theorem trace_exponent_parity (h : ℕ) : ((3^h+1)/2)%2 = (h+1)%2 := by
  have H : ∀ n : ℕ, 3^n % 4 = if n%2=0 then 1 else 3 := by
    intro n
    induction n with
    | zero => decide
    | succ n ih =>
      rw [pow_succ, Nat.mul_mod, ih]
      by_cases hn : n%2=0
      · have hh : (n+1)%2 ≠ 0 := by omega
        simp [hn,hh]
      · have hh : (n+1)%2 = 0 := by omega
        simp [hn,hh]
  have := H h
  split at this <;> omega

theorem trace_zero_character (h : ℕ) (hc : Fintype.card F = 3^h * 3^h)
    (a : F) (ha : a ≠ 0) (ht : a^(3^h) = -a) :
    quadraticChar F a = (-1 : ℤ)^(h+1) := by
  have hc3 : ringChar F = 3 := ringChar.eq F 3
  have hne : ringChar F ≠ 2 := by omega
  have hpos : 0 < 3^h := by positivity
  have hp : a^(3^h-1) = -1 := by
    apply mul_right_cancel₀ ha
    rw [← pow_succ, Nat.sub_add_cancel (by omega), ht, neg_one_mul]
  have H := quadraticChar_eq_pow_of_char_ne_two' hne a
  rw [hc, trace_exponent_identity, pow_mul, hp] at H
  rw [neg_one_pow_eq_pow_mod_two, trace_exponent_parity] at H
  have H' : (quadraticChar F a : F) = (-1 : F)^(h+1) := by
    rw [neg_one_pow_eq_pow_mod_two]
    exact H
  rcases quadraticChar_dichotomy ha with ha1 | ha1 <;>
    rcases neg_one_pow_eq_or ℤ (h+1) with hb | hb <;> rw [ha1,hb]
  all_goals
    have H'' : (quadraticChar F a : F) = (((-1:ℤ)^(h+1) : ℤ) : F) := by
      push_cast
      exact H'
    rw [ha1,hb] at H''
    norm_num at H''
    have h3 : (3:F)=0 := CharP.cast_eq_zero F 3
    have hneg : (-1:F) ≠ 1 := by
      intro hn
      have h1 : (1:F)=0 := by linear_combination h3 + hn
      exact one_ne_zero h1
    first | exact (hneg H''.symm).elim | exact (hneg H'').elim


theorem trace_negative_one (h : ℕ) (hc : Fintype.card F = 3^h * 3^h) :
    quadraticChar F (-1) = 1 := by
  apply (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)).mpr
  rw [FiniteField.isSquare_neg_one_iff, hc, Nat.mul_mod, Nat.pow_mod]
  have H : ∀ n : ℕ, 3^n % 4 = 1 ∨ 3^n % 4 = 3 := by
    intro n
    induction n with
    | zero => decide
    | succ n ih =>
      rw [pow_succ, Nat.mul_mod]
      rcases ih with hh | hh <;> simp [hh]
  rcases H h with hh | hh <;> simp [hh]

theorem trace_discriminant (h : ℕ) (hc : Fintype.card F = 3^h * 3^h)
    (e u v w : F) (he : e ≠ 0)
    (hu : u+u^(3^h)=e) (hv : v+v^(3^h)=e) (hw : w+w^(3^h)=e) :
    ¬IsSquare (-(u+v+w)/(u*v*w)) ↔
      u+v+w ≠ 0 ∧ quadraticChar F u * quadraticChar F v * quadraticChar F w = (-1 : ℤ)^h := by
  have hn := trace_fibre_nonzero h e he u hu
  have hn' := trace_fibre_nonzero h e he v hv
  have hn'' := trace_fibre_nonzero h e he w hw
  by_cases hs : u+v+w=0
  · simp [hs, IsSquare.zero]
  have hd : (-(u+v+w)/(u*v*w)) ≠ 0 := div_ne_zero (neg_ne_zero.mpr hs) (mul_ne_zero (mul_ne_zero hn hn') hn'')
  have H := trace_zero_character h hc (u+v+w) hs (trace_fibre_triple h e u v w hu hv hw)
  have Hm : (-(u+v+w)/(u*v*w))*(u*v*w) = -(u+v+w) := by field_simp
  have Hc := congrArg (quadraticChar F) Hm
  rw [map_mul, map_mul, map_mul, ← neg_one_mul (u+v+w), map_mul, trace_negative_one h hc, one_mul, H, pow_succ] at Hc
  simp only [neg_one_mul] at Hc
  rw [quadraticChar_neg_one_iff_not_isSquare.symm, and_iff_right hs]
  constructor
  · intro hd'
    rw [hd'] at Hc
    linarith
  · intro Hp
    rw [Hp] at Hc
    rcases neg_one_pow_eq_or ℤ h with hh | hh <;> rw [hh] at Hc <;> linarith

theorem trace_cap_iff (h : ℕ) (hc : Fintype.card F = 3^h * 3^h)
    (e : F) (he : e ≠ 0) (B : Set F)
    (ht : ∀ b ∈ B, b+b^(3^h)=e)
    (hsize : ∀ b ∈ B, ∃ c ∈ B, c ≠ b) :
    IsCap B ↔
      (∀ b ∈ B, quadraticChar F b = (-1 : ℤ)^h) ∧
      (∀ u ∈ B, ∀ v ∈ B, ∀ w ∈ B,
        u ≠ v → v ≠ w → u ≠ w → u+v+w ≠ 0) := by
  have h3 : (3:F)=0 := CharP.cast_eq_zero F 3
  have hn : ∀ b ∈ B, b ≠ 0 := fun b hb => trace_fibre_nonzero h e he b (ht b hb)
  have hp : ∀ u ∈ B, ∀ v ∈ B, u+v ≠ 0 :=
    fun u hu v hv => trace_fibre_pair h e he u v (ht u hu) (ht v hv)
  rw [cap_iff h3 B hn hp]
  constructor
  · intro H
    constructor
    · intro b hb
      obtain ⟨c,hc',hcb⟩ := hsize b hb
      have H' := (trace_discriminant h hc e c c b he (ht c hc') (ht c hc') (ht b hb)).mp
        (H c hc' c hc' b hb (fun heq => hcb heq.2))
      rw [← pow_two, quadraticChar_sq_one (hn c hc'), one_mul] at H'
      exact H'.2
    · intro u hu v hv w hw huv hvw huw
      exact ((trace_discriminant h hc e u v w he (ht u hu) (ht v hv) (ht w hw)).mp
        (H u hu v hv w hw (fun H' => huv H'.1))).1
  · rintro ⟨Hc,Hs⟩ u hu v hv w hw Hnc
    apply (trace_discriminant h hc e u v w he (ht u hu) (ht v hv) (ht w hw)).mpr
    constructor
    · by_contra Hz
      have Hz' : u+v+w=0 := by simpa using Hz
      have huv : u ≠ v := by
        intro hh
        have h' : v=w := by
          rw [hh] at Hz'
          linear_combination -Hz' + v*h3
        exact Hnc ⟨hh,h'⟩
      have hvw : v ≠ w := by
        intro hh
        have h' : u=v := by
          rw [← hh] at Hz'
          linear_combination Hz' - v*h3
        exact Hnc ⟨h',hh⟩
      have huw : u ≠ w := by
        intro hh
        have h' : u=v := by
          rw [←hh] at Hz'
          linear_combination -Hz' + u*h3
        exact huv h'
      exact Hs u hu v hv w hw huv hvw huw Hz'
    · rw [Hc u hu,Hc v hv,Hc w hw]
      rcases neg_one_pow_eq_or ℤ h with hh | hh <;> simp [hh]

end FiniteGeometry.PuncturedParabolas
