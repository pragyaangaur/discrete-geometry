import Mathlib

namespace DiscreteGeometry.BinaryCompression
set_option autoImplicit false

theorem angle_delta (a b A B g : ℝ)
    (h : g*(a+b-b*A-a*B) = a*A+b*B-(a+b)*A*B+(a+b)*a*b) :
    (g-A)*(a+b-b*A-a*B) = b*((1-A)^2+a^2-1+A+B+a*b-A*B) := by
  linear_combination h

theorem gap (m b A B a g D : ℝ)
    (hb : 0 ≤ b) (ha : 0 ≤ A) (hc : 0 ≤ B)
    (hd : 0 < D) (hdm : D ≤ m) (hprod : A*B ≤ a*b)
    (htrig : 1+A ≤ (1-A)^2+a^2)
    (h : (g-A)*D = b*((1-A)^2+a^2-1+A+B+a*b-A*B)) :
    2*b*A ≤ m*(g-A) := by
  have h1 : 2*b*A ≤ (g-A)*D := by
    rw [h]
    nlinarith [mul_le_mul_of_nonneg_left
      (show 2*A ≤ (1-A)^2+a^2-1+A+B+a*b-A*B by linarith) hb]
  have hp : 0 ≤ g-A := nonneg_of_mul_nonneg_left (le_trans (by positivity) h1) hd
  nlinarith [mul_le_mul_of_nonneg_left hdm hp]

theorem loss_identity (a b A B g s t : ℝ)
    (h : g*(a+b-b*A-a*B) = a*A+b*B-(a+b)*A*B+(a+b)*a*b) :
    g*(a+b)*(a+b-b*A*s^2-a*B*t^2)
        - (a+b)*((a+b)*a*b+a*A+b*B)+A*B*(a*t+b*s)^2 =
    b*A*((a+b)*(g-B))*(1-s^2)+a*B*((a+b)*(g-A))*(1-t^2)-a*b*A*B*(s-t)^2 := by
  linear_combination (a+b)*h

theorem loss_nonneg (a b A B g s t : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h₁ : 2*a*B ≤ (a+b)*(g-B)) (h₂ : 2*b*A ≤ (a+b)*(g-A))
    (hs : s^2 ≤ 1) (ht : t^2 ≤ 1) (h : (s-t)^2 ≤ 2*(2-s^2-t^2)) :
    0 ≤ b*A*((a+b)*(g-B))*(1-s^2)+a*B*((a+b)*(g-A))*(1-t^2)-a*b*A*B*(s-t)^2 := by
  have h3 := mul_le_mul_of_nonneg_left h₁
    (show 0 ≤ b*A*(1-s^2) from mul_nonneg (by positivity) (by linarith))
  have h4 := mul_le_mul_of_nonneg_left h₂
    (show 0 ≤ a*B*(1-t^2) from mul_nonneg (by positivity) (by linarith))
  linarith only [h3,h4,mul_le_mul_of_nonneg_left h (show 0 ≤ a*b*A*B by positivity)]

theorem cost (l p q u v x y z : ℝ) :
    (l^2+p^2+q^2-(p*v-q*u)^2)*
      ((1-u^2-v^2)*x^2+y^2+z^2-(u*y+v*z)^2)
      -(1-u^2-v^2)*(l*x+p*y+q*z)^2 =
    (l*y-((1-v^2)*p+u*v*q)*x)^2+(l*z-((1-u^2)*q+u*v*p)*x)^2-(u*(l*y-((1-v^2)*p+u*v*q)*x)+v*(l*z-((1-u^2)*q+u*v*p)*x))^2+
      (((1-v^2)*p+u*v*q)*z-((1-u^2)*q+u*v*p)*y)^2 := by
  ring

theorem projection (u v y z : ℝ) (h : u^2+v^2 ≤ 1) :
    (u*y+v*z)^2 ≤ y^2+z^2 := by
  nlinarith only [sq_nonneg (u*z-v*y),
    mul_le_mul_of_nonneg_right h (show 0 ≤ y^2+z^2 by positivity)]

theorem contraction (f c z v g : ℝ) (hg : 0 < g) (h : f^2+g*c^2 ≤ 1) :
    (f*z+c*v)^2 ≤ z^2+v^2/g := by
  have h1 := mul_le_mul_of_nonneg_right h (show 0 ≤ g*z^2+v^2 by positivity)
  rw [← sub_le_iff_le_add', le_div_iff₀ hg]
  nlinarith only [h1,sq_nonneg (f*v-g*c*z)]

theorem mixed_gap (A k u v : ℝ) (hA : 0 ≤ A) (hk : 0 < k) (hu : 0 < u)
    (hv : 0 < v) (h₁ : 3-u^2 ≤ A) (h₂ : 3-v^2 ≤ k^2*A) :
    (3-u*v)*(u+k*v) ≤ A*((2+3*k)*v+(k+3*k^2+k^3)*u) := by
  by_cases h : (1-k)*(u-v) ≤ 0
  · have he : (3-u*v)*(u+k*v) ≤ A*v+k^3*A*u := by
      linarith only [h,mul_le_mul_of_nonneg_left h₁ hv.le,
        mul_le_mul_of_nonneg_left h₂ (show 0 ≤ k*u by positivity)]
    apply he.trans
    apply sub_nonneg.mp
    ring_nf
    positivity
  · rcases lt_or_ge k 1 with hlt|hge
    · have hh : v < u := by
        by_contra! hle
        exact h (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))
      have ht : 3-u*v ≤ k^2*A := by nlinarith
      apply (mul_le_mul_of_nonneg_right ht (show 0 ≤ u+k*v by positivity)).trans
      have hc : k^3 ≤ 1 := pow_le_one₀ hk.le hlt.le
      linarith only [mul_le_mul_of_nonneg_right hc (show 0 ≤ A*v by positivity),
        show 0 ≤ A*v+3*k*A*v+k*A*u+2*k^2*A*u+k^3*A*u by positivity]
    · have hh : u < v := by
        by_contra! hle
        exact h (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
      have ht : 3-u*v ≤ A := by nlinarith
      apply (mul_le_mul_of_nonneg_right ht (show 0 ≤ u+k*v by positivity)).trans
      linarith only [mul_le_mul_of_nonneg_right hge (show 0 ≤ A*u by positivity),
        show 0 ≤ 2*A*v+2*k*A*v+3*k^2*A*u+k^3*A*u by positivity]

theorem symmetric_gap (k : ℝ) (hk : 0 < k) :
    12 ≤ (2+3*k+k^2)+(2+3/k+1/k^2) := by
  field_simp
  nlinarith only [mul_nonneg (sq_nonneg (k-1)) (show 0 ≤ k^2+5*k+1 by positivity)]


theorem sharp_gap (A k u v m b g D : ℝ)
    (hA : 0 ≤ A) (hk : 0 < k) (hu : 0 < u) (hv : 0 < v)
    (hm : 0 < m) (hb : 0 < b) (hd : 0 < D)
    (h₁ : 3-u^2 ≤ A) (h₂ : 3-v^2 ≤ k^2*A)
    (hD : D*(u+k*v) = m*(u+k*v-k*A*(v+k*u)))
    (hg : (g-A)*D = b*A*(u^2-1+A+k^2+k*u*v-k^2*A)) :
    b*A*(2+3*k+k^2) ≤ m*(g-A) := by
  have h3 := mixed_gap A k u v hA hk hu hv h₁ h₂
  have h4 := mul_le_mul_of_nonneg_left h3 hk.le
  have h5 := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ u+k*v by positivity)
  have he : (2+3*k+k^2)*(u+k*v-k*A*(v+k*u)) ≤
      (u^2-1+A+k^2+k*u*v-k^2*A)*(u+k*v) := by linarith only [h4,h5]
  apply le_of_mul_le_mul_right _ (show 0 < D*(u+k*v) by positivity)
  calc
    _ = m*b*A*((2+3*k+k^2)*(u+k*v-k*A*(v+k*u))) := by rw [hD]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left he (show 0 ≤ m*b*A by positivity)
    _ = m*(g-A)*(D*(u+k*v)) := by linear_combination -m*(u+k*v)*hg

theorem weighted_loss_nonneg (L R a b A B g s t : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h₁ : a*B*R ≤ (a+b)*(g-B)) (h₂ : b*A*L ≤ (a+b)*(g-A))
    (hs : s^2 ≤ 1) (ht : t^2 ≤ 1) (h : (s-t)^2 ≤ L*(1-t^2)+R*(1-s^2)) :
    0 ≤ b*A*((a+b)*(g-B))*(1-s^2)+a*B*((a+b)*(g-A))*(1-t^2)-a*b*A*B*(s-t)^2 := by
  have h3 := mul_le_mul_of_nonneg_left h₁
    (show 0 ≤ b*A*(1-s^2) from mul_nonneg (by positivity) (by linarith))
  have h4 := mul_le_mul_of_nonneg_left h₂
    (show 0 ≤ a*B*(1-t^2) from mul_nonneg (by positivity) (by linarith))
  linarith only [h3,h4,mul_le_mul_of_nonneg_left h (show 0 ≤ a*b*A*B by positivity)]

theorem pair_gap (A k u v : ℝ) (hA : 0 ≤ A) (hk : 0 < k)
    (hu : 2 ≤ u) (hv : 2 ≤ v) :
    (3+4*k+k^2)*(u+k*v-k*A*(v+k*u)) ≤
    (u^2-1+A+k^2+k*u*v-k^2*A)*(u+k*v) := by
  have hu0 : 0 < u := by linarith
  have hv0 : 0 < v := by linarith
  have h1 : 0 ≤ u^2-4+A := by nlinarith
  have h2 : 0 ≤ u*v-4 := by nlinarith
  have h3 : 0 ≤ (u^2-4+A+k*(u*v-4))*(u+k*v) +
      k*A*((3+4*k)*v+k*(2+4*k+k^2)*u) := by positivity
  linarith only [h3]

theorem pair_loss (k s t : ℝ) (hk : 0 < k) :
    4*k*(1+k)*(k+k^2-k*s^2-k^2*t^2)+k*((1-k^2)^2-(s-k^2*t)^2) =
    k^3*((3+4*k+k^2)*(1-t^2)+(3+4/k+1/k^2)*(1-s^2)-(s-t)^2) := by
  field_simp
  ring

theorem pair_sum (k : ℝ) (hk : 0 < k) :
    16 ≤ (3+4*k+k^2)+(3+4/k+1/k^2) := by
  field_simp
  nlinarith only [mul_nonneg (sq_nonneg (k-1)) (show 0 ≤ k^2+6*k+1 by positivity)]

theorem pair_support (s t : ℝ) (h : (s-t)^2 ≤ 8*(1-t^2)+8*(1-s^2)) :
    5*(s-t)^2 ≤ 16 := by
  nlinarith only [h,sq_nonneg (s+t)]

theorem outer_identity (A B x y : ℝ) :
    2*A*(1+A)*((x+y)^2+(y-x)^2)/2-A^2*((x+y)+(y-x))^2/2+
      B*((1+(x+y))^2+(-1+(y-x))^2)/4 =
    2*A*((1+A)*x^2+y^2)+B*((1+x)^2+y^2)/2 := by
  ring

theorem outer_ellipse (x y : ℝ)
    (h : 2*(1/3)*((1+1/3)*x^2+y^2)+(1/45)*((1+x)^2+y^2)/2 ≤
      2*(1/3+1/45)) :
    81*x^2+2*x+61*y^2 ≤ 63 ∧ (81*x+1)^2 ≤ 5104 := by
  constructor
  · linarith only [h]
  · linarith only [h,sq_nonneg y]

theorem finite_obstruction :
    let A : ℝ := (1-1/20^2)/3
    let B := A*(1-4/20^2)/15
    let x : ℝ := 87/100
    2*A*(1+A)*x^2+B*(1+x)^2/2-2*(A+B) = 356573/2000000000 := by
  norm_num

theorem four_energy (m S n p q k h : ℝ) (hs : m ≤ S)
    (hk : 0 ≤ k) (hu : h ≤ S-m)
    (ha : k+p ≤ n) (hb : q+m*p ≤ m*n) :
    h*k+q+S*p ≤ S*n := by
  nlinarith only [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hs),
    mul_le_mul_of_nonneg_right hu hk, hb]

theorem four_gap (a b d : ℝ) :
    (a+b+d)*(a*b+a*d+b*d)-a*b*d =
      (a+b)*(a+d)*(b+d) := by ring

theorem four_split (a b c d : ℝ) :
    let q := a*b+a*d+b*d
    let m := a+b+c+d
    let h := m-(a*b*c+a*b*d+a*c*d+b*c*d)
    h-m*(1-q) = (a+b)*(a+d)*(b+d) := by
  dsimp
  ring

theorem four_factor (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d)
    (hh : 0 < a+b+c+d-(a*b*c+a*b*d+a*c*d+b*c*d)) :
    let q := a*b+a*d+b*d
    let m := a+b+c+d
    let h := m-(a*b*c+a*b*d+a*c*d+b*c*d)
    0 < c*(b+c)*h+a*d*(m*c^2*(q-1)+(a+b+d)*q-a*b*d) := by
  dsimp
  have gap : 0 < (a+b)*(a+d)*(b+d) := by positivity
  have v := four_gap a b d
  have s := four_split a b c d
  dsimp at s
  by_cases hq : 1 ≤ a*b+a*d+b*d
  · have hu : 0 ≤ a*b+a*d+b*d-1 := by linarith
    rw [add_sub_assoc ((a+b+c+d)*c^2*(a*b+a*d+b*d-1)), v]
    exact add_pos (mul_pos (mul_pos hc (add_pos hb hc)) hh) (mul_pos (mul_pos ha hd)
      (add_pos_of_nonneg_of_pos (mul_nonneg (by positivity) hu) gap))
  · have had : 0 < 1-a*d := by
      nlinarith only [hq, mul_pos ha hb, mul_pos hb hd]
    have e := mul_pos (mul_pos hc (add_pos hb (mul_pos hc had))) hh
    have f := mul_pos (mul_pos ha hd) (mul_pos (sq_pos_of_pos hc) gap)
    have g := mul_pos (mul_pos ha hd) gap
    linarith only [e, f, g, congrArg (fun t : ℝ => a*d*c^2*t) s,
      congrArg (fun t : ℝ => a*d*t) v]

theorem two_slope (A B a e : ℝ) (ha : e ≤ a) (h : 0 ≤ A)
    (he : 0 ≤ B+e*A) : 0 ≤ B+a*A := by
  linarith only [he, mul_le_mul_of_nonneg_right ha h]

theorem two_argument (u x : ℝ) :
    (9-4*u*x^2)*(9-3*u^2*x^2)+8*u*x*(x*(9-u^2*x^2)) =
      81+9*u*(4-3*u)*x^2+4*u^3*x^4 := by ring

theorem two_envelope (x : ℝ) :
    (9-4*x^2)*(9-3*x^2)+8*x*(x*(9-x^2)) -
      ((9-4*x^2)^2+(x*(9-x^2))^2) = x^4*(6-x^2) := by ring

theorem two_denominator (b c d Z : ℝ) :
    1+Z*(b+c+d)-b*c-b*d =
      1-b*c-b*d-c*d+Z*(b+c+d-b*c*d)+c*d*(1+b*Z) := by ring

theorem two_remainder (A B r T m U : ℝ) (hr : r^2-T*r+m*U = 0) :
    (A*r+B)*r = (B+T*A)*r-m*U*A := by
  linear_combination A*hr

theorem two_root_gap (r T m U : ℝ) (hr : r^2-T*r+m*U = 0)
    (ht : T ≤ 2*r) (hu : r ≤ T) : T*(T-r) ≤ 2*m*U := by
  linarith only [hr, mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr hu)]

theorem two_lower (A B p r T m U : ℝ) (ht : 0 < T)
    (hr : r ≤ T) (hp : A ≤ p) (hn : 0 ≤ p)
    (hu : T*(T-r) ≤ 2*m*U) :
    T*(B+T*A)-2*m*U*p ≤ T*(B+r*A) := by
  linarith only [mul_le_mul_of_nonneg_right hu hn,
    mul_le_mul_of_nonneg_left hp (mul_nonneg ht.le (sub_nonneg.mpr hr))]

end DiscreteGeometry.BinaryCompression
