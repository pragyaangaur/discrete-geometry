import Mathlib

/-! Exact row connectors. Membership in the step ideal is proved inside
any complex subring containing the required roots of unity. -/
namespace DiscreteGeometry.ExactRows

def Step (R : Subring ℂ) (w x : ℂ) : Prop :=
  ∃ q ∈ R, x = (1-w)*q

variable {R : Subring ℂ} {w x y : ℂ}

theorem Step.add (hx : Step R w x) (hy : Step R w y) : Step R w (x+y) := by
  obtain ⟨a,ha,rfl⟩ := hx
  obtain ⟨b,hb,rfl⟩ := hy
  exact ⟨a+b,R.add_mem ha hb,by ring⟩

theorem Step.sub (hx : Step R w x) (hy : Step R w y) : Step R w (x-y) := by
  obtain ⟨a,ha,rfl⟩ := hx
  obtain ⟨b,hb,rfl⟩ := hy
  exact ⟨a-b,R.sub_mem ha hb,by ring⟩

theorem Step.scale (hx : Step R w x) (hy : y ∈ R) : Step R w (y*x) := by
  obtain ⟨a,ha,rfl⟩ := hx
  exact ⟨y*a,R.mul_mem hy ha,by ring⟩

theorem power_gap (hw : w ∈ R) (n : ℕ) : Step R w (1-w^n) := by
  induction n with
  | zero => exact ⟨0,R.zero_mem,by simp⟩
  | succ n ih =>
    obtain ⟨a,ha,h⟩ := ih
    refine ⟨a+w^n,R.add_mem ha (R.pow_mem hw n),?_⟩
    rw [mul_add, ← h, pow_succ]
    ring

theorem change_root (hw : w ∈ R) (n : ℕ) (hx : Step R (w^n) x) :
    Step R w x := by
  obtain ⟨a,ha,rfl⟩ := hx
  rw [mul_comm]
  exact (power_gap hw n).scale ha

theorem inverse_mem (hx : x ∈ R) (m : ℕ) (hp : x^(2*m+1)=1)
    (hne : x ≠ 1) : (1+x)⁻¹ ∈ R := by
  have aux : ∀ j : ℕ, ∃ q ∈ R, (1+x)*q*(x-1)=x^(2*j+1)-x := by
    intro j
    induction j with
    | zero => exact ⟨0,R.zero_mem,by simp⟩
    | succ j ih =>
      obtain ⟨a,ha,h⟩ := ih
      refine ⟨a+x^(2*j+1),R.add_mem ha (R.pow_mem hx _),?_⟩
      rw [show 2*(j+1)+1=2*j+1+2 by omega, pow_add]
      linear_combination h
  obtain ⟨q,hq,h⟩ := aux m
  rw [hp] at h
  have hi : (1+x)*(-q)=1 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hne)
    linear_combination -h
  rw [inv_eq_of_mul_eq_one_right hi]
  exact R.neg_mem hq

theorem trace_inverse (hx : x ∈ R) (hxy : x*y=1) (m : ℕ)
    (hp : (x^2)^(2*m+1)=1) (hne : x^2 ≠ 1) : (x+y)⁻¹ ∈ R := by
  have ht : x*(x+y)=1+x^2 := by linear_combination hxy
  have hn : x ≠ 0 := by intro h; simp [h] at hxy
  have h := R.mul_mem hx (inverse_mem (R.pow_mem hx 2) m hp hne)
  rw [← ht,mul_inv,← mul_assoc,mul_inv_cancel₀ hn,one_mul] at h
  exact h

theorem five_shift (hw : w ∈ R) (i : ℕ) (hi : x = w^i) (hne : x+y ≠ 0)
    (hinv : (x+y)⁻¹ ∈ R) :
    Step R w ((x-1)/(x+y)) ∧
    (x-1)/(x+y)+(y-1)/(x+y) = 1-2/(x+y) := by
  constructor
  · rw [div_eq_mul_inv,mul_comm,hi]
    apply Step.scale _ (by rw [← hi]; exact hinv)
    simpa using (power_gap hw 0).sub (power_gap hw i)
  · field_simp
    ring

theorem one_shift (hw : w ∈ R) (hw1 : w ≠ 1)
    (a b z r r' : ℂ) (i j l : ℕ)
    (hu : x=w^i) (hv : y=w^j) (hb : b = -(w^l)) (hz : z = -x)
    (ha : a ∈ R) (ha' : a⁻¹ ∈ R) (ha0 : a ≠ 0)
    (hxy : x*y=1) (hinv : (x+y)⁻¹ ∈ R) (htr : x+y ≠ 0)
    (hwab : b^2=a^2*w)
    (h1 : r+a^2*r'=a*(1-2/(x+y)))
    (h2 : r+b^2*r'=2*b-z+b^2*y) :
    Step R w r ∧ Step R w r' := by
  have hxg : Step R w (1-x) := by rw [hu]; exact power_gap hw i
  have hyg : Step R w (1-y) := by rw [hv]; exact power_gap hw j
  have hbg : Step R w (b-z) := by
    rw [hb,hz]
    convert (power_gap hw l).sub hxg using 1
    ring
  obtain ⟨p,hp,hp'⟩ := hxg
  obtain ⟨q,hq,hq'⟩ := hyg
  obtain ⟨d,hd,hd'⟩ := hbg
  let A := -(a*(x+y)⁻¹*p*q)
  let B := y*d^2
  have hA : A ∈ R := R.neg_mem (R.mul_mem (R.mul_mem (R.mul_mem ha hinv) hp) hq)
  have hB : B ∈ R := R.mul_mem (hv.symm ▸ R.pow_mem hw j) (R.pow_mem hd 2)
  have t1 : r+a^2*r'=(1-w)^2*A := by
    rw [h1]
    calc
      _ = -(a*(x+y)⁻¹*(1-x)*(1-y)) := by
        field_simp
        linear_combination hxy
      _ = _ := by rw [hp',hq']; unfold A; ring
  have t2 : r+b^2*r'=(1-w)^2*B := by
    rw [h2]
    calc
      _ = y*(b-z)^2 := by rw [hz]; linear_combination -(2*b+x)*hxy
      _ = _ := by rw [hd']; unfold B; ring
  have cancel : a^2*r'=(1-w)*(A-B) := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr (Ne.symm hw1))
    rw [hwab] at t2
    linear_combination t1 - t2
  constructor
  · refine ⟨(1-w)*A-(A-B),R.sub_mem (R.mul_mem (R.sub_mem R.one_mem hw) hA)
        (R.sub_mem hA hB),?_⟩
    linear_combination t1 - cancel
  · refine ⟨(a⁻¹)^2*(A-B),R.mul_mem (R.pow_mem ha' 2) (R.sub_mem hA hB),?_⟩
    field_simp
    linear_combination cancel

end DiscreteGeometry.ExactRows
