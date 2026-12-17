import Mathlib

namespace DiscreteGeometry.FinalArray
set_option autoImplicit false

theorem localization (z ρ u x F : ℝ) :
    (1+u)*(1-ρ)+z*(ρ-2)+z^2+x*z+F*z^2 =
    (z-1+ρ/2)^2+(1-ρ)*u+x*z+F*z^2-ρ^2/4 := by
  ring

theorem interval (z ρ : ℝ) (hρ : 0 < ρ)
    (hz : (z-1+ρ/2)^2 < ρ^2/4) : 1-ρ < z ∧ z < 1 := by
  constructor
  · by_contra! h
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (show z-1+ρ ≤ 0 by linarith) hρ.le]
  · by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) hρ.le]

theorem minimum (a f r v : ℝ) (ha : 0 < a) (hf : 0 < f) :
    a*f*r^2 + a*f/(a+f)*r^2 ≤ a*((r-v)^2+f*r^2)+f*v^2 := by
  have hd : 0 < a+f := by positivity
  rw [div_mul_eq_mul_div, ← le_sub_iff_add_le', div_le_iff₀ hd]
  nlinarith only [sq_nonneg ((a+f)*v-a*r)]

theorem radial (a f : ℝ) (ha : 0 < a) (hf : 0 < f) :
    (f+1)/(1+a/f^2) ≤ f+f/(a+f) := by
  field_simp
  nlinarith [sq_nonneg a]

theorem tangent (d n c : ℝ) (hn : 0 < n) :
    2*c*d-c^2*n ≤ d^2/n := by
  rw [le_div_iff₀ hn]
  nlinarith only [sq_nonneg (d-c*n)]

theorem skew (x y m : ℝ) (hs : x+y < 2*m)
    (hp : 0 < m^2-(x+y)*m+x*y) : x < m ∧ y < m := by
  constructor
  · by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ m-y by linarith)]
  · by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ m-x by linarith)]

theorem tail (ρ F : ℝ) (hr : 0 < ρ) (hu : ρ ≤ 1/9)
    (hf : F < 81*ρ^2/256) : 13*F < 16*ρ/9 := by
  nlinarith [mul_le_mul_of_nonneg_right hu hr.le]

/-- The coordinate estimate near weights supported on at most two axes. -/
theorem boundary_ratio (a b c d L H : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 ≤ d)
    (axis : Real.sqrt (a*b*c) ≤ H)
    (remaining : L ≤ H + 20 * Real.sqrt (b*c*d)) :
    L/H ≤ 1 + 20 * Real.sqrt (d/a) := by
  have hh : 0 < H := lt_of_lt_of_le (by positivity) axis
  have eq : Real.sqrt (d/a) * Real.sqrt (a*b*c) = Real.sqrt (b*c*d) := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp
  rw [div_le_iff₀ hh]
  have m := mul_le_mul_of_nonneg_left axis (show 0 ≤ Real.sqrt (d/a) by positivity)
  rw [eq] at m
  linarith

/-- Compactness argument for a ratio whose denominator can vanish.
    The continuous error vanishes there. Outside the admissible locus a
    positive denominator gives ratio at most one. -/
theorem interior_maximum {X : Type*} [TopologicalSpace X]
    (s A : Set X) (L H err : X → ℝ)
    (compact : IsCompact s) (hl : ContinuousOn L s)
    (hh : ContinuousOn H s) (he : Continuous err)
    (vanish : ∀ x ∈ s, H x = 0 → err x = 0)
    (admissible : ∀ x ∈ s, H x ≠ 0 → 1 < L x / H x → x ∈ A)
    (bound : ∀ x ∈ s, H x ≠ 0 → 1 < L x / H x → L x / H x ≤ 1 + err x)
    (y : X) (hy : y ∈ s) (ny : H y ≠ 0) (vy : 1 < L y / H y) :
    ∃ x ∈ s, x ∈ A ∧ H x ≠ 0 ∧ 1 < L x / H x ∧
      ∀ z ∈ s, L z / H z ≤ L x / H x := by
  let t := {x ∈ s | L y / H y - 1 ≤ err x}
  have ct : IsCompact t := compact.inter_right (isClosed_le continuous_const he)
  have yt : y ∈ t := ⟨hy, by linarith [bound y hy ny vy]⟩
  have sub : t ⊆ s := fun _ hx => hx.1
  have hn : ∀ x ∈ t, H x ≠ 0 := by
    intro x hx hz
    linarith [hx.2, vanish x hx.1 hz]
  have cr : ContinuousOn (fun x => L x / H x) t := (hl.mono sub).div (hh.mono sub) hn
  obtain ⟨x,hx,m⟩ := ct.exists_isMaxOn ⟨y,yt⟩ cr
  have mx : L y / H y ≤ L x / H x := m yt
  have vx := lt_of_lt_of_le vy mx
  refine ⟨x,hx.1,admissible x hx.1 (hn x hx) vx,hn x hx,vx,?_⟩
  intro z hz
  by_cases h : L z / H z ≤ L y / H y
  · exact h.trans mx
  have vz := vy.trans (lt_of_not_ge h)
  have nz : H z ≠ 0 := by
    intro eq
    rw [eq, div_zero] at vz
    linarith
  exact m (show z ∈ t from ⟨hz, by linarith [bound z hz nz vz]⟩)

theorem no_kink (c M : ℝ) (hc : 0 < c) (hm : 0 < M)
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 → c*t ≤ M*t^2) : False := by
  let t := min 1 (c/(2*M))
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ c/(2*M) := min_le_right _ _
  have hh := (le_div_iff₀ (by positivity : 0 < 2*M)).mp ht'
  have he := mul_le_mul_of_nonneg_right hh ht.le
  nlinarith only [he,h t ht (min_le_left _ _),mul_pos hc ht]

theorem projected_transfer (a b t x y p q : ℝ)
    (ha : 0 < a+t) (hb : 0 < b-t) :
    (1+(a^2/(a+t)-a)*x+(b^2/(b-t)-b)*y) -
      (1+t*((p-x)-(q-y))) =
    t*(q-p)+t^2*(x/(a+t)+y/(b-t)) := by
  field_simp
  ring

theorem angular_exchange (a b x y S T : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hs : 0 < S) (ht : 0 < T) :
    (b-a)*((1/S+2/(T*(1+b^2)))-(1/S+2/(T*(1+a^2))))+
        (b-a)^2*(x/b+y/a) =
    (b-a)^2/(a*b)*(a*x+b*y-2*a*b*(a+b)/(T*(1+a^2)*(1+b^2))) := by
  field_simp
  ring

theorem angular_diagonal (a b S T : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hs : 0 < S) (ht : 0 < T) :
    a*(1/S+2/(T*(1+a^2)))-2*a*b*(a+b)/(T*(1+a^2)*(1+b^2)) =
    a*(1/S+2*(1-a*b)/(T*(1+a^2)*(1+b^2))) := by
  field_simp
  ring

theorem angular_minor (a b x y z w K B : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hx : a*(x^2+y^2)-K = a*B) (hz : b*(z^2+w^2)-K = b*B)
    (hd : 0 ≤ (a*x^2+b*z^2-K)*(a*y^2+b*w^2-K)-(a*x*y+b*z*w)^2) :
    (x*z+y*w)^2 ≤ B^2 := by
  apply le_of_mul_le_mul_left _ (show 0 < a*b by positivity)
  have he := congrArg₂ (· * ·) hx hz
  linarith only [he,hd]

open Filter Topology

/-- The limiting cost of stretching one edge controls the gain over collapse. -/
theorem collapse_limit {F : ℝ → ℝ} {s : ℝ} (hc : ConvexOn ℝ Set.univ F)
    (hl : Tendsto (fun t => F t / t) atTop (𝓝 s)) :
    F 1 ≤ F 0 + s := by
  have hzero : Tendsto (fun t : ℝ => F 0 / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h : F 1 - F 0 ≤ s - 0 := by
    apply ge_of_tendsto (hl.sub hzero)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have hp : 0 < t := by linarith
    have ha : 0 ≤ 1-1/t := sub_nonneg.mpr (by rw [div_le_iff₀ hp]; linarith)
    have he := hc.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ t) ha
      (show 0 ≤ 1/t by positivity) (by ring)
    simp only [smul_eq_mul,mul_zero,zero_add,div_mul_cancel₀ _ hp.ne'] at he
    change F 1 - F 0 ≤ F t / t - F 0 / t
    field_simp at he ⊢
    linarith only [he]
  linarith

private def smoothing (r s t u : ℝ) :=
  (r*s)^2+(r*t)^2+(r*u)^2+(s*t)^2+(s*u)^2+(t*u)^2 +
  5*(r^2*(s*t+s*u+t*u)+s^2*(r*t+r*u+t*u)+
     t^2*(r*s+r*u+s*u)+u^2*(r*s+r*t+s*t)) + 14*r*s*t*u

private theorem smoothing_nonneg (r s t u : ℝ)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : 0 ≤ u) :
    0 ≤ smoothing r s t u := by
  unfold smoothing
  positivity

set_option maxHeartbeats 4000000 in
/-- Sharp six-variable inequality for the arc quadratic, by pairwise squares. -/
theorem six_newton (a b c d e f : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f) :
    100*(a + b + c + d + e + f)*(a*b*c*d*e + a*b*c*d*f + a*b*c*e*f + a*b*d*e*f + a*c*d*e*f + b*c*d*e*f) ≤
      9*(a*b*c + a*b*d + a*b*e + a*b*f + a*c*d + a*c*e + a*c*f + a*d*e + a*d*f + a*e*f + b*c*d + b*c*e + b*c*f + b*d*e + b*d*f + b*e*f + c*d*e + c*d*f + c*e*f + d*e*f)^2 := by
  apply sub_nonneg.mp
  have eq : 9*(a*b*c + a*b*d + a*b*e + a*b*f + a*c*d + a*c*e + a*c*f + a*d*e + a*d*f + a*e*f + b*c*d + b*c*e + b*c*f + b*d*e + b*d*f + b*e*f + c*d*e + c*d*f + c*e*f + d*e*f)^2 -
      100*(a + b + c + d + e + f)*(a*b*c*d*e + a*b*c*d*f + a*b*c*e*f + a*b*d*e*f + a*c*d*e*f + b*c*d*e*f) =
      (a-b)^2 * smoothing c d e f +
      (a-c)^2 * smoothing b d e f +
      (a-d)^2 * smoothing b c e f +
      (a-e)^2 * smoothing b c d f +
      (a-f)^2 * smoothing b c d e +
      (b-c)^2 * smoothing a d e f +
      (b-d)^2 * smoothing a c e f +
      (b-e)^2 * smoothing a c d f +
      (b-f)^2 * smoothing a c d e +
      (c-d)^2 * smoothing a b e f +
      (c-e)^2 * smoothing a b d f +
      (c-f)^2 * smoothing a b d e +
      (d-e)^2 * smoothing a b c f +
      (d-f)^2 * smoothing a b c e +
      (e-f)^2 * smoothing a b c d := by
    unfold smoothing
    ring
  rw [eq]
  have hab := smoothing_nonneg c d e f hc hd he hf
  have hac := smoothing_nonneg b d e f hb hd he hf
  have had := smoothing_nonneg b c e f hb hc he hf
  have hae := smoothing_nonneg b c d f hb hc hd hf
  have haf := smoothing_nonneg b c d e hb hc hd he
  have hbc := smoothing_nonneg a d e f ha hd he hf
  have hbd := smoothing_nonneg a c e f ha hc he hf
  have hbe := smoothing_nonneg a c d f ha hc hd hf
  have hbf := smoothing_nonneg a c d e ha hc hd he
  have hcd := smoothing_nonneg a b e f ha hb he hf
  have hce := smoothing_nonneg a b d f ha hb hd hf
  have hcf := smoothing_nonneg a b d e ha hb hd he
  have hde := smoothing_nonneg a b c f ha hb hc hf
  have hdf := smoothing_nonneg a b c e ha hb hc he
  have hef := smoothing_nonneg a b c d ha hb hc hd
  positivity

/-- Keep the part of the exterior square supported entirely in the complement. -/
theorem mixed_absorb (x y z U : ℝ) (hu : 0 < U) (hz : 2*z^2 ≤ U^2) :
    2*z*x*y ≤ U*(y^2+x^2/2) := by
  apply le_of_mul_le_mul_left _ hu
  linarith only [sq_nonneg (U*y-z*x),
    mul_le_mul_of_nonneg_right hz (sq_nonneg x)]

theorem sharpen_defect (d q t X U z h x y : ℝ) (hu : 0 < U) (hx : 0 ≤ X)
    (hd : d-q/3+t^2/4 ≤ X*(1-y^2)+2*z*h)
    (hz : 2*z^2 ≤ U^2) (hb : U*h = X*x*y) (hp : x^2+y^2 ≤ 1) :
    d ≤ q/3+3*X/2-t^2/4 := by
  have h1 := mul_le_mul_of_nonneg_left (mixed_absorb x y z U hu hz) hx
  have h2 := mul_le_mul_of_nonneg_left
    (show x^2 ≤ 1 by nlinarith) (show 0 ≤ U*X by positivity)
  apply le_of_mul_le_mul_left _ hu
  linarith only [h1,h2,congrArg (fun a : ℝ => 2*z*a) hb,
    mul_le_mul_of_nonneg_left hd hu.le]

theorem paired_angles (a b S T r : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hs : 0 < S) (ht : 0 < T)
    (hr : r ≤ 1/S+2*(1-a*b)/(T*(1+a^2)*(1+b^2))) :
    let P := 1/S+2/(T*(1+a^2))
    let Q := 1/S+2/(T*(1+b^2))
    2*(a+b)^2/(T*(1+a^2)*(1+b^2)) ≤ P+Q-2*r ∧
    a^2*P+b^2*Q+2*a*b*r ≤ (a+b)^2*(1/S+2/(T*(1+a^2)*(1+b^2))) := by
  dsimp only
  constructor
  · apply le_trans _ (sub_le_sub_left (mul_le_mul_of_nonneg_left hr (by norm_num : (0:ℝ) ≤ 2)) _)
    apply le_of_eq
    field_simp
    ring
  · apply le_trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hr
      (show 0 ≤ 2*a*b by positivity))) _
    apply le_of_eq
    field_simp
    ring

theorem majority_gap (p m r s u T : ℝ) :
    2*s^2*(p+m+r)*(p+r)-m*(2*p*s^2+p^2*(s*u+T)) =
    2*s^2*(p+r)^2+2*m*r*s^2-m*p^2*(s*u+T) := by ring

theorem majority_angle (s u m r : ℝ) (h : s^2+u^2 = 1) :
    (s*m+u)*(s*r+u)-1 = -s*(s*(1-m*r)-u*(m+r)) := by
  linear_combination h

theorem majority_chord (x y b c : ℝ) (h : 0 ≤ x) (k : x ≤ y) :
    (y-x)*c+x*(c+b*y-y^2) ≤ y*(c+b*x-x^2) := by
  linarith only [mul_nonneg (mul_nonneg h (h.trans k)) (sub_nonneg.mpr k)]

theorem majority_acute (x u : ℝ) :
    let z := 1+x
    2*z^2*(1-u^2)^2-(1-z*u)*(z^2+1-z*u-z*u^3) =
    u*(u+3)*(1-u)^2+(1-u)*(2+7*u-3*u^2-2*u^3)*x+
    (1-u)*(1+4*u-u^2-u^3)*x^2+u*x^3 := by
  dsimp only
  ring

theorem majority_obtuse (z h : ℝ) :
    2*z^2*(1+z*h)^2+2*z*(1+z*h)*(z+h)*h^2-
    (1+z*h)*(z^2+1+z*h+z*h^3) =
    z^2-1+h*z*(3*z^2-2)+h^2*z^2*(2*z^2+1)+
    h^3*z*(2*z^2+1)+h^4*z^2 := by ring

theorem majority_diagonal (h v : ℝ) :
    2*(1-h^2)^2+5*(1+h)*v*(1-h^2)*h+(4*h^2-2)*(1+h)^2*v^2 =
    (1+h)^2*(2*(1-h)^2*(1-v^2)+5*v*(1-v)*(1-h)*h+v^2*h*(1+h)) := by ring

theorem chain_secant (x y t A B q : ℝ) :
    ((1+t*x)*(A*(1+x)+B)-x*q*(1+x))*(1+y)-
    ((1+t*y)*(A*(1+y)+B)-y*q*(1+y))*(1+x) =
    (x-y)*((t*A-q)*(1+x)*(1+y)-(1-t)*B) := by ring

theorem chain_order (x y t B : ℝ) (ht : t < 1) (hb : 0 < B)
    (h : (1-t)*B*(1+x) ≤ (1-t)*B*(1+y)) : x ≤ y := by
  have hpos : 0 < (1-t)*B := mul_pos (sub_pos.mpr ht) hb
  linarith only [le_of_mul_le_mul_left h hpos]


/-- The pole contributions to H(1) are nonnegative. Their rates are
bounded by the rate at the largest pole. -/
theorem pole_rate {ι : Type*} (s : Finset ι) (x a : ι → ℝ) (j : ι)
    (hj : j ∈ s) (hmax : ∀ i ∈ s, x i ≤ x j) (hlt : x j < 1)
    (ha : ∀ i ∈ s, 0 ≤ a i) (H : ℝ) (hs : ∑ i ∈ s, a i ≤ H)
    (hx : 0 ≤ x j) :
    (∑ i ∈ s, a i * (x i / (1-x i))) ≤ H * (x j / (1-x j)) ∧ a j ≤ H := by
  have h : 0 < 1-x j := sub_pos.mpr hlt
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right hs (div_nonneg hx h.le))
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (ha i hi)
    apply (div_le_div_iff₀ (sub_pos.mpr ((hmax i hi).trans_lt hlt)) h).mpr
    nlinarith only [hmax i hi]
  · exact (Finset.single_le_sum ha hj).trans hs

theorem pole_residue (H A x c J : ℝ) (hx : 0 < x) (hl : x < 1)
    (hA : A*x*(1-x) = c) (hc : J*c = x^2) (hJ : 0 ≤ J)
    (ha : A ≤ H) : x/(1-x) ≤ J*H := by
  apply (div_le_iff₀ (sub_pos.mpr hl)).mpr
  have he : J*A*(1-x) = x := by
    apply mul_right_cancel₀ hx.ne'
    linear_combination J * hA + hc
  exact he.ge.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha hJ) (sub_pos.mpr hl).le)

theorem paired_gap (m r p F : ℝ) (hu : 0 < m+r)
    (hg : (p+r)*(p+(m+r)) < m*p*(1+p*F)) :
    r*(p+(m+r))^2 < m*p^2*((m+r)*F-1) := by
  linarith only [mul_lt_mul_of_pos_left hg hu]

theorem pole_finish (m u r p S D H J : ℝ)
    (hm : 0 < m) (hu : 0 < u) (hp : 0 < p)
    (hh : 0 ≤ H) (hj : 0 ≤ J) (h : u*p*H ≤ S)
    (hd : D ≤ H*(J*H)) (hg : r*S^2 < m*p^2*(u*D)) : u*r < m*J := by
  apply lt_of_mul_lt_mul_right _ (sq_nonneg S)
  have hsq : (u*p*H)^2 ≤ S^2 := by
    gcongr
  linarith only [mul_lt_mul_of_pos_left hg hu,
    mul_le_mul_of_nonneg_left hd (show 0 ≤ m*u^2*p^2 by positivity),
    mul_le_mul_of_nonneg_left hsq (mul_nonneg hm.le hj)]

theorem pole_scale (m u r p S D H x : ℝ)
    (hm : 0 < m) (hu : 0 < u) (hp : 0 < p) (hs : 0 < S)
    (hx : 0 ≤ x) (hl : x < 1) (h : u*p*H ≤ S)
    (hd : D ≤ H*(x/(1-x))) (hg : r*S^2 < m*p^2*(u*D))
    (he : u=m+r) (ht : S=p+u) : r*S < u*(p+r)*x := by
  have hd' : D*(1-x) ≤ H*x := by
    rw [← mul_div_assoc] at hd
    exact (le_div_iff₀ (sub_pos.mpr hl)).mp hd
  have hstep : r*S^2*(1-x) < m*p*S*x := by
    linarith only [mul_lt_mul_of_pos_right hg (sub_pos.mpr hl),
      mul_le_mul_of_nonneg_left hd' (show 0 ≤ m*p^2*u by positivity),
      mul_le_mul_of_nonneg_left h (show 0 ≤ m*p*x by positivity)]
  have hi : u*(p+r)=r*S+m*p := by rw [ht,he]; ring
  rw [hi]
  apply lt_of_mul_lt_mul_right _ hs.le
  linarith only [hstep]

theorem tail_chart (v r z y : ℝ) (hz : 0 < z) (hv : v*z=r)
    (h : 3*r^2 < 8*(y+z)*z) : (3*v^2-8)*z < 8*y := by
  rw [← hv] at h
  apply lt_of_mul_lt_mul_right _ hz.le
  linarith only [h]

theorem schur_gradient (a b c : ℝ) (hab : a < b) (hc : 1/2 < a+b+c) :
    a*(a+c-1/2) < b*(b+c-1/2) := by
  linarith only [mul_pos (sub_pos.mpr hab) (sub_pos.mpr hc)]


/-- The two restrictions retaining the product b of the paired weights,
in the scale where the full squared comass equals S. -/
theorem pole_product (m u r p S D H J x b : ℝ)
    (hm : 0 < m) (hu : 0 < u) (hl : x < 1) (h : u*p*H = S-u*b)
    (hd : D ≤ H*(x/(1-x))) (hj : D ≤ H*(J*H))
    (hg : r*S^2 < m*p^2*(u*D)) (he : u=m+r) (ht : S=p+u) :
    u*r*S^2 < m*J*(S-u*b)^2 ∧ r*S^2 < u*x*((p+r)*S-m*p*b) := by
  constructor
  · rw [← h]
    linarith only [mul_lt_mul_of_pos_left hg hu,
      mul_le_mul_of_nonneg_left hj (show 0 ≤ m*u^2*p^2 by positivity)]
  · rw [← mul_div_assoc] at hd
    have hd' := (le_div_iff₀ (sub_pos.mpr hl)).mp hd
    have hi : u*(p+r)=r*S+m*p := by rw [ht,he]; ring
    linarith only [mul_lt_mul_of_pos_right hg (sub_pos.mpr hl),
      mul_le_mul_of_nonneg_left hd' (show 0 ≤ m*p^2*u by positivity),
      congrArg (fun t : ℝ => m*p*x*t) h, congrArg (fun t : ℝ => S*x*t) hi]
end DiscreteGeometry.FinalArray
