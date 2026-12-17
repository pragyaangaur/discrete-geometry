import Mathlib

namespace DiscreteGeometry.PfaffianSix

/-- Quartic invariant of the normal form, expressed through the six-by-six matrix. -/
theorem quartic (a b c d e : ℝ) :
    (6*(a*e)^2 + 4*((a*b)^2+(a*c)^2+(a*d)^2+(b*c)^2+(b*d)^2+(c*d)^2)
      - 2*((a*e)^2 + 4*a*b*c*d))/4 =
    a^2*(b^2+c^2+d^2+e^2) + (b^2*c^2+b^2*d^2+c^2*d^2-2*a*b*c*d) := by ring

theorem pfaffian (a b c d : ℝ) :
    (a*b-c*d)*(a*c-b*d)*(a*d-b*c) =
      (a^2+b^2+c^2+d^2)*(a*b*c*d) -
        a^2*(b^2*c^2+b^2*d^2+c^2*d^2) - (b*c*d)^2 := by ring

theorem defect (U S L X T : ℝ) (hu : 0 ≤ U) (hs : 0 ≤ S)
    (h : S ≤ U) (hl : 0 ≤ L) (ht : T ≤ (U+S)*X-U*L) :
    U*(L-2*X) ≤ 2*|T| := by
  rcases le_total L (2*X) with hx | hx
  · exact (mul_nonpos_of_nonneg_of_nonpos hu (sub_nonpos.mpr hx)).trans (by positivity)
  · nlinarith [mul_nonneg (sub_nonneg.mpr h) hl,
      mul_le_mul_of_nonneg_left hx hs, neg_le_abs T]

theorem normal (a b c d : ℝ) (h : b^2+c^2+d^2 ≤ a^2) :
    a^2*(b^2*c^2+b^2*d^2+c^2*d^2-2*(a*b*c*d)) ≤
      2*|(a*b-c*d)*(a*c-b*d)*(a*d-b*c)| := by
  apply defect (a^2) (b^2+c^2+d^2) _ (a*b*c*d) _ (by positivity) (by positivity) h (by positivity)
  rw [pfaffian]
  nlinarith [sq_nonneg (b*c*d)]

theorem root (E Y B : ℝ) (hE : 0 < E) (hy : Y*(E-Y)=B)
    (hl : E/2 ≤ Y) (hn : 100*B ≤ 9*E^2) : 9*E ≤ 10*Y := by
  by_contra! bad
  have h1 : 0 < 9*E-10*Y := by linarith
  have h2 : 0 < 10*Y-E := by linarith
  nlinarith [mul_pos h1 h2]

theorem refined (E Y B : ℝ) (hy : Y*(E-Y)=B)
    (hl : 9*E ≤ 10*Y) (hz : Y ≤ E) :
    9*E^2-10*B ≤ 9*E*Y := by
  nlinarith [mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr hz)]

theorem certify (A C R Y : ℝ) (ha : 0 < A) (hc : 0 ≤ C)
    (h : A ≤ Y) (hp : C ≤ A*R) : C ≤ Y*R := by
  have hr := nonneg_of_mul_nonneg_right (hc.trans hp) ha
  exact hp.trans (mul_le_mul_of_nonneg_right h hr)

theorem large (E Y M U : ℝ) (hE : 0 < E) (hm : 0 ≤ M)
    (hl : 9*E ≤ 10*Y) (hu : Y < U) : E-M-U ≤ U := by linarith

theorem comparison (E Y B M U D T : ℝ) (hE : 0 < E) (hm : 0 ≤ M)
    (hl : 9*E ≤ 10*Y) (hy : Y*(E-Y)=B)
    (hcert : M*B+2*|T| ≤ Y*(D+E*M-B))
    (hdef : E-M-U ≤ U → U*(D-U*(E-M-U)) ≤ 2*|T|) :
    U ≤ Y := by
  by_contra! bad
  have hu : 0 < U := by linarith
  have hgap : 0 < U+Y+M-E := by linarith
  have he : 2*|T| ≤ Y*(D-Y*(E-M-Y)) := by
    nlinarith [congrArg (fun x : ℝ => M*x) hy,congrArg (fun x : ℝ => Y*x) hy]
  have hp : 0 ≤ D-Y*(E-M-Y) := by
    apply nonneg_of_mul_nonneg_right _ (show 0 < Y by linarith)
    exact (by positivity : 0 ≤ 2*|T|).trans he
  have hstrict : U*(Y*(E-M-Y)-U*(E-M-U)) > 0 := by
    nlinarith [mul_pos hu (mul_pos (sub_pos.mpr bad) hgap)]
  have hb := hdef (large E Y M U hE hm hl bad)
  nlinarith [mul_le_mul_of_nonneg_right bad.le hp]

theorem square (a b t : ℝ) (ht : 0 ≤ t) :
    0 ≤ t*(a^2+b^2-2*a*b) := by
  exact mul_nonneg ht (by nlinarith [sq_nonneg (a-b)])

/-- The scalar six-step bound conditional on the normal form and the
polynomial certificate. The variables are the normal form entries and invariants. -/
theorem bound (a b c d e E Y B M A : ℝ)
    (hE : 0 < E) (hm : 0 ≤ M) (hb : 0 ≤ B)
    (hy : Y*(E-Y)=B) (hl : E/2 ≤ Y) (hn : 100*B ≤ 9*E^2)
    (hnorm : a^2+b^2+c^2+d^2+e^2=E-M)
    (ha : 0 < A) (hay : A ≤ Y)
    (hc : M*B+2*|(a*b-c*d)*(a*c-b*d)*(a*d-b*c)| ≤
      A*(a^2*(b^2+c^2+d^2+e^2) + (b^2*c^2+b^2*d^2+c^2*d^2-2*a*b*c*d)+E*M-B)) :
    a^2 ≤ Y := by
  have hcert := certify _ _ _ _ ha (by positivity) hay hc
  apply comparison E Y B M (a^2) _ _ hE hm (root E Y B hE hy hl hn) hy hcert
  intro h
  have hsum : E-M-a^2 = b^2+c^2+d^2+e^2 := by linarith
  rw [hsum]
  have ht := normal a b c d (by linarith [sq_nonneg e])
  linarith

end DiscreteGeometry.PfaffianSix
