import Mathlib

/-!
# Item 38. The class number identity and the list of D with G(D) = 1, for D ≤ 427

Source (Part II, Section II.10) counts minimum-hull polyhexes with the numbers

* `r D`, the number of `(t, a, b) ∈ ℤ³` with `3t² + 4(a² + ab + b²) = D`,
* `r0 D`, `rl D`, `r0l D`, `r3 D`, the numbers of solutions of `4(a² + ab + b²) = D`,
  `3t² + 4a² = D`, `4a² = D` and `3t² = D`,

and defines `G D = ω(D)/12 · (r + r0 + 3 rl + 3 r0l) + (r3 + [D = 0])/6` with `ω = 1` if `3 ∣ D`
and `ω = 1/2` otherwise. `H D` is the Hurwitz class number, defined here as the weighted number
of reduced positive definite forms `(a, b, c)` with `b² − 4ac = −D`, `|b| ≤ a ≤ c` and `b ≥ 0`
when `|b| = a` or `a = c`, the forms `(k, 0, k)` with weight `1/2` and `(k, k, k)` with weight
`1/3`. (That reduced forms represent the classes once each is Gauss's reduction theory, which is
not formalised here; the definition by reduced forms is the usual one for computation.)

* `class_number_identity_le`: for `1 ≤ D ≤ 427`, `D ≡ 0, 3 (mod 4)` and `9 ∤ D`,
  `r D = 6 (1 − (−D/3)) H D`, with the Legendre symbol `(−D/3)` written out by `D mod 3`.
* `G_eq_one_iff`: for `D ≤ 427` with `D ≡ 0, 3, 4, 7 (mod 12)`, `G D = 1` exactly for the
  23 values in Source's list.

The counts are first restricted to the box `[-11, 11]`, which holds every solution when
`D ≤ 427`, and then evaluated by `decide +kernel` (kernel reduction, no `native_decide`).
-/

namespace DiscreteGeometry.Item38

open Finset

def Qf (a b : ℤ) : ℤ := a ^ 2 + a * b + b ^ 2

lemma four_Qf_ge_a (a b : ℤ) : 3 * a ^ 2 ≤ 4 * Qf a b := by
  unfold Qf; nlinarith [sq_nonneg (a + 2 * b)]

lemma four_Qf_ge_b (a b : ℤ) : 3 * b ^ 2 ≤ 4 * Qf a b := by
  unfold Qf; nlinarith [sq_nonneg (2 * a + b)]

lemma Qf_nonneg (a b : ℤ) : 0 ≤ Qf a b := by
  have := four_Qf_ge_a a b; nlinarith [sq_nonneg a]

/-! ## The counts, as stated -/

noncomputable def r (D : ℕ) : ℕ :=
  Set.ncard {x : ℤ × ℤ × ℤ | 3 * x.1 ^ 2 + 4 * Qf x.2.1 x.2.2 = (D : ℤ)}
noncomputable def r0 (D : ℕ) : ℕ := Set.ncard {x : ℤ × ℤ | 4 * Qf x.1 x.2 = (D : ℤ)}
noncomputable def rl (D : ℕ) : ℕ := Set.ncard {x : ℤ × ℤ | 3 * x.1 ^ 2 + 4 * x.2 ^ 2 = (D : ℤ)}
noncomputable def r0l (D : ℕ) : ℕ := Set.ncard {a : ℤ | 4 * a ^ 2 = (D : ℤ)}
noncomputable def r3 (D : ℕ) : ℕ := Set.ncard {t : ℤ | 3 * t ^ 2 = (D : ℤ)}

/-- `ω(D)`. -/
def omega (D : ℕ) : ℚ := if D % 3 = 0 then 1 else 1 / 2

noncomputable def G (D : ℕ) : ℚ :=
  omega D / 12 * (r D + r0 D + 3 * rl D + 3 * r0l D) + (r3 D + if D = 0 then 1 else 0) / 6

/-- The reduced positive definite forms `(a, b, c)` of discriminant `−D`. -/
def RF (D : ℕ) : Set (ℤ × ℤ × ℤ) :=
  {f | 0 < f.1 ∧ f.2.1 ^ 2 - 4 * f.1 * f.2.2 = -(D : ℤ) ∧ |f.2.1| ≤ f.1 ∧ f.1 ≤ f.2.2 ∧
    ((|f.2.1| = f.1 ∨ f.1 = f.2.2) → 0 ≤ f.2.1)}

/-- Weight `1/2` for `(k, 0, k)`, `1/3` for `(k, k, k)`, `1` otherwise. -/
def wt (f : ℤ × ℤ × ℤ) : ℚ :=
  if f.2.1 = 0 ∧ f.1 = f.2.2 then 1 / 2 else if f.2.1 = f.1 ∧ f.1 = f.2.2 then 1 / 3 else 1

/-- The Hurwitz class number. -/
noncomputable def H (D : ℕ) : ℚ := ∑ᶠ f ∈ RF D, wt f

/-- The Legendre symbol `(−D/3)`. -/
def chi3 (D : ℕ) : ℚ := if D % 3 = 0 then 0 else if D % 3 = 2 then 1 else -1

/-! ## Restriction to a box -/

def box : Finset ℤ := Icc (-11) 11

lemma mem_box {x : ℤ} (h : 3 * x ^ 2 ≤ 427) : x ∈ box := by
  simp only [box, mem_Icc]; constructor <;> nlinarith

def rB (D : ℕ) : ℕ :=
  ((box ×ˢ box ×ˢ box).filter (fun x => 3 * x.1 ^ 2 + 4 * Qf x.2.1 x.2.2 = (D : ℤ))).card
def r0B (D : ℕ) : ℕ := ((box ×ˢ box).filter (fun x => 4 * Qf x.1 x.2 = (D : ℤ))).card
def rlB (D : ℕ) : ℕ := ((box ×ˢ box).filter (fun x => 3 * x.1 ^ 2 + 4 * x.2 ^ 2 = (D : ℤ))).card
def r0lB (D : ℕ) : ℕ := (box.filter (fun a => 4 * a ^ 2 = (D : ℤ))).card
def r3B (D : ℕ) : ℕ := (box.filter (fun t => 3 * t ^ 2 = (D : ℤ))).card

lemma r_eq (D : ℕ) (hD : D ≤ 427) : r D = rB D := by
  rw [r, rB, ← Set.ncard_coe_finset]
  congr 1
  ext ⟨t, a, b⟩
  simp only [Set.mem_ofPred_eq, coe_filter, mem_product]
  constructor
  · intro h
    have h1 := four_Qf_ge_a a b
    have h2 := four_Qf_ge_b a b
    have h3 := Qf_nonneg a b
    have hD' : (D : ℤ) ≤ 427 := by exact_mod_cast hD
    refine ⟨⟨mem_box ?_, mem_box ?_, mem_box ?_⟩, h⟩ <;> nlinarith [sq_nonneg t, sq_nonneg a]
  · exact fun h => h.2

lemma r0_eq (D : ℕ) (hD : D ≤ 427) : r0 D = r0B D := by
  rw [r0, r0B, ← Set.ncard_coe_finset]
  congr 1
  ext ⟨a, b⟩
  simp only [Set.mem_ofPred_eq, coe_filter, mem_product]
  constructor
  · intro h
    have h1 := four_Qf_ge_a a b
    have h2 := four_Qf_ge_b a b
    have hD' : (D : ℤ) ≤ 427 := by exact_mod_cast hD
    exact ⟨⟨mem_box (by linarith), mem_box (by linarith)⟩, h⟩
  · exact fun h => h.2

lemma rl_eq (D : ℕ) (hD : D ≤ 427) : rl D = rlB D := by
  rw [rl, rlB, ← Set.ncard_coe_finset]
  congr 1
  ext ⟨t, a⟩
  simp only [Set.mem_ofPred_eq, coe_filter, mem_product]
  constructor
  · intro h
    have hD' : (D : ℤ) ≤ 427 := by exact_mod_cast hD
    exact ⟨⟨mem_box (by nlinarith [sq_nonneg a]), mem_box (by nlinarith [sq_nonneg t])⟩, h⟩
  · exact fun h => h.2

lemma r0l_eq (D : ℕ) (hD : D ≤ 427) : r0l D = r0lB D := by
  rw [r0l, r0lB, ← Set.ncard_coe_finset]
  congr 1
  ext a
  simp only [Set.mem_ofPred_eq, coe_filter]
  constructor
  · intro h
    have hD' : (D : ℤ) ≤ 427 := by exact_mod_cast hD
    exact ⟨mem_box (by nlinarith [sq_nonneg a]), h⟩
  · exact fun h => h.2

lemma r3_eq (D : ℕ) (hD : D ≤ 427) : r3 D = r3B D := by
  rw [r3, r3B, ← Set.ncard_coe_finset]
  congr 1
  ext t
  simp only [Set.mem_ofPred_eq, coe_filter]
  constructor
  · intro h
    have hD' : (D : ℤ) ≤ 427 := by exact_mod_cast hD
    exact ⟨mem_box (by nlinarith), h⟩
  · exact fun h => h.2

/-! ## Reduced forms in the box -/

def cOf (D : ℕ) (p : ℤ × ℤ) : ℤ := (p.2 ^ 2 + D) / (4 * p.1)

def redB (D : ℕ) : Finset (ℤ × ℤ) :=
  ((Icc 1 11) ×ˢ box).filter (fun p => 4 * p.1 ∣ p.2 ^ 2 + D ∧ |p.2| ≤ p.1 ∧ p.1 ≤ cOf D p ∧
    ((|p.2| = p.1 ∨ p.1 = cOf D p) → 0 ≤ p.2))

def form (D : ℕ) (p : ℤ × ℤ) : ℤ × ℤ × ℤ := (p.1, p.2, cOf D p)

lemma RF_eq (D : ℕ) (hD : D ≤ 427) : RF D = ↑((redB D).image (form D)) := by
  have hD' : (D : ℤ) ≤ 427 := by exact_mod_cast hD
  ext ⟨a, b, c⟩
  simp only [RF, Set.mem_ofPred_eq, coe_image, Set.mem_image, mem_coe, redB, mem_filter,
    mem_product, mem_Icc, form, Prod.mk.injEq]
  constructor
  · rintro ⟨ha, hdisc, hb, hac, hs⟩
    have hb2 := abs_le.mp hb
    have hsq : b ^ 2 ≤ a ^ 2 := by nlinarith
    have h4 : b ^ 2 + D = 4 * a * c := by linarith
    have hq : cOf D (a, b) = c := by
      simp only [cOf]; rw [h4, Int.mul_ediv_cancel_left _ (by positivity)]
    refine ⟨(a, b), ⟨⟨⟨by omega, by nlinarith⟩, mem_box (by nlinarith)⟩, ?_, hb, ?_, ?_⟩,
      rfl, rfl, hq⟩
    · exact ⟨c, by rw [h4]⟩
    · rw [hq]; exact hac
    · rw [hq]; exact hs
  · rintro ⟨⟨a', b'⟩, ⟨⟨⟨ha1, -⟩, -⟩, hdvd, hb, hac, hs⟩, rfl, rfl, rfl⟩
    refine ⟨by simp only at ha1 ⊢; omega, ?_, hb, hac, hs⟩
    simp only [cOf]
    rw [Int.mul_ediv_cancel' hdvd]; ring

def H12B (D : ℕ) : ℕ :=
  ∑ p ∈ redB D, (if p.2 = 0 ∧ p.1 = cOf D p then 6 else if p.2 = p.1 ∧ p.1 = cOf D p then 4 else 12)

lemma H_eq (D : ℕ) (hD : D ≤ 427) : 12 * H D = H12B D := by
  rw [H, RF_eq D hD, finsum_mem_coe_finset, sum_image]
  · rw [mul_sum, H12B]; push_cast
    refine sum_congr rfl fun p _ => ?_
    show (12 : ℚ) * wt (p.1, p.2, cOf D p) = _
    unfold wt
    dsimp only
    split_ifs <;> first | norm_num | (exfalso; tauto)
  · intro p _ q _ h
    simp only [form, Prod.mk.injEq] at h
    exact Prod.ext h.1 h.2.1

/-! ## Fast evaluation of `rB` -/

def cnt (m : ℤ) : ℕ := ((box ×ˢ box).filter (fun p => 4 * Qf p.1 p.2 = m)).card

lemma rB_eq (D : ℕ) : rB D = ∑ t ∈ box, cnt (D - 3 * t ^ 2) := by
  rw [rB, card_filter, sum_product]
  refine sum_congr rfl fun t _ => ?_
  rw [cnt, card_filter]
  refine sum_congr rfl fun p _ => ?_
  exact if_congr ⟨fun h => by linarith, fun h => by linarith⟩ rfl rfl

/-- The numbers of `(a, b) ∈ [-11, 11]²` with `a² + ab + b² = k`, for `k < 108`. -/
def tab : List ℕ := [1, 6, 0, 6, 6, 0, 0, 12, 0, 6, 0, 0, 6, 12, 0, 0, 6, 0, 0, 12, 0, 12, 0, 0, 0,
  6, 0, 6, 12, 0, 0, 12, 0, 0, 0, 0, 6, 12, 0, 12, 0, 0, 0, 12, 0, 0, 0, 0, 6, 18, 0, 0, 12, 0, 0,
  0, 0, 12, 0, 0, 0, 12, 0, 12, 6, 0, 0, 12, 0, 0, 0, 0, 0, 12, 0, 6, 12, 0, 0, 12, 0, 6, 0, 0,
  12, 0, 0, 0, 0, 0, 0, 24, 0, 12, 0, 0, 0, 12, 0, 0, 6, 0, 0, 12, 0, 0, 0, 0]

lemma cnt_tab : ∀ k : ℕ, k < 108 → cnt (4 * (k : ℤ)) = tab.getD k 0 := by decide +kernel

def cEval (m : ℤ) : ℕ := if m < 0 ∨ m % 4 ≠ 0 then 0 else tab.getD (m / 4).toNat 0

lemma cnt_eval (m : ℤ) (hm : m ≤ 427) : cnt m = cEval m := by
  unfold cEval
  split_ifs with h
  · rw [cnt, card_eq_zero, filter_eq_empty_iff]
    intro p _ hp
    have := Qf_nonneg p.1 p.2
    generalize Qf p.1 p.2 = q at hp this
    omega
  · push Not at h
    obtain ⟨k, hk, rfl⟩ : ∃ k : ℕ, k < 108 ∧ m = 4 * (k : ℤ) :=
      ⟨(m / 4).toNat, by omega, by omega⟩
    rw [cnt_tab k hk]
    congr; omega

def rFast (D : ℕ) : ℕ := ∑ t ∈ box, cEval (D - 3 * t ^ 2)

lemma rB_fast (D : ℕ) (hD : D ≤ 427) : rB D = rFast D := by
  rw [rB_eq, rFast]
  refine sum_congr rfl fun t _ => cnt_eval _ ?_
  have : (D : ℤ) ≤ 427 := by exact_mod_cast hD
  nlinarith [sq_nonneg t]

/-! ## The finite checks -/

lemma identity_check : ∀ D < 428, 1 ≤ D → (D % 4 = 0 ∨ D % 4 = 3) → D % 9 ≠ 0 →
    2 * rFast D = (if D % 3 = 0 then 1 else if D % 3 = 2 then 0 else 2) * H12B D := by
  decide +kernel

/-- Source's list of the `D` with `G(D) = 1`, restricted to `D ≤ 427`. -/
def Glist : List ℕ := [0, 3, 4, 7, 15, 19, 24, 27, 40, 43, 51, 67, 88, 115, 123, 135, 163, 187,
  216, 232, 235, 243, 267]

lemma G_check : ∀ D < 428, (D % 12 = 0 ∨ D % 12 = 3 ∨ D % 12 = 4 ∨ D % 12 = 7) →
    ((if D % 3 = 0 then 2 else 1) * (rFast D + r0B D + 3 * rlB D + 3 * r0lB D) +
      4 * (r3B D + if D = 0 then 1 else 0) = 24 ↔ D ∈ Glist) := by
  decide +kernel

/-! ## The theorems -/

/-- **The class number identity for `D ≤ 427`.** -/
theorem class_number_identity_le (D : ℕ) (h1 : 1 ≤ D) (h2 : D ≤ 427) (h4 : D % 4 = 0 ∨ D % 4 = 3)
    (h9 : ¬ 9 ∣ D) : (r D : ℚ) = 6 * (1 - chi3 D) * H D := by
  have hc := identity_check D (by omega) h1 h4 (by omega)
  rw [← rB_fast D h2, ← r_eq D h2] at hc
  have hH := H_eq D h2
  have hc' : (2 * r D : ℚ) =
      ((if D % 3 = 0 then 1 else if D % 3 = 2 then 0 else 2 : ℕ) : ℚ) * (H12B D : ℚ) := by
    exact_mod_cast hc
  rw [← hH] at hc'
  unfold chi3
  split_ifs at hc' ⊢ <;> push_cast at hc' <;> linarith

/-- **The `D ≤ 427` with `G(D) = 1`.** Among `D ≡ 0, 3, 4, 7 (mod 12)` with `D ≤ 427`,
`G(D) = 1` exactly for the 23 values of `Glist`, which are the values of Source's list up to 427. -/
def GN (D : ℕ) : ℕ := (if D % 3 = 0 then 2 else 1) * (rFast D + r0B D + 3 * rlB D + 3 * r0lB D) +
  4 * (r3B D + if D = 0 then 1 else 0)

lemma G_eq_GN (D : ℕ) (h2 : D ≤ 427) : G D = (GN D : ℚ) / 24 := by
  rw [G, omega, GN, r_eq D h2, r0_eq D h2, rl_eq D h2, r0l_eq D h2, r3_eq D h2, rB_fast D h2]
  push_cast
  split_ifs <;> ring

theorem G_eq_one_iff (D : ℕ) (h2 : D ≤ 427)
    (h12 : D % 12 = 0 ∨ D % 12 = 3 ∨ D % 12 = 4 ∨ D % 12 = 7) : G D = 1 ↔ D ∈ Glist := by
  rw [← G_check D (by omega) h12, G_eq_GN D h2, div_eq_one_iff_eq (by norm_num)]
  norm_cast

end DiscreteGeometry.Item38
