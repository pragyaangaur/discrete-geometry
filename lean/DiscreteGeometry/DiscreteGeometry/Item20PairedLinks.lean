import Mathlib

namespace DiscreteGeometry.PairedLinks
set_option autoImplicit false

theorem alignment (a b A B K : ℝ) (h : b*A-a*B=(a-b)*K) :
    b^2*A+a^2*B-2*a*b*K = a*b*(A+B+2*K)-(a+b)^2*K := by
  linear_combination (b-a)*h

theorem sum_bound (a b f g : ℝ) (ha : (1+a^2)*f=1) (hb : (1+b^2)*g=1) :
    a*f+b*g-a*b*(a+b)*f*g=(a+b)*f*g := by
  linear_combination -b*g*ha-a*f*hb

theorem split (p r c : ℝ) :
    2*(p+c+r)*((p+c+r)-c)-2*c*p = 2*(p+r)^2+2*c*r := by
  ring

theorem threshold (S D T m c : ℝ) (hs : 0 < S) (hd : 0 < D) (ht : 0 < T)
    (hm : 2*S^2/(2*S+D*T) < m) (hc : c*D*T ≤ 2*S*(S-c)) : c < m := by
  apply lt_of_le_of_lt _ hm
  apply (le_div_iff₀ (by positivity : 0 < 2*S+D*T)).mpr
  linarith

theorem bracket (g c x : ℝ) :
    HasDerivAt (fun t => Real.sin (g+t)-(t+c)*Real.cos (g+t))
      ((x+c)*Real.sin (g+x)) x := by
  convert (show HasDerivAt (fun t => Real.sin (g+t)-(t+c)*Real.cos (g+t)) _ x
    from (((hasDerivAt_id' x).const_add g).sin.sub
      (((hasDerivAt_id' x).add_const c).mul ((hasDerivAt_id' x).const_add g).cos))) using 1
  ring

theorem difference (g c x : ℝ) :
    HasDerivAt (fun t => 2*(Real.sin (g+t)-t*Real.cos (g+t))^2+
      2*c*t*Real.cos (g+t)^2-c*(Real.sin (g+t)*Real.cos (g+t)+Real.sin g*Real.cos g+t))
      (4*x*Real.sin (g+x)*(Real.sin (g+x)-(x+c)*Real.cos (g+x))) x := by
  have i := hasDerivAt_id' x
  have s := (i.const_add g).sin
  have u := (i.const_add g).cos
  convert ((((s.sub (i.mul u)).pow 2).const_mul 2).add
    ((i.const_mul (2*c)).mul (u.pow 2))).sub
      ((((s.mul u).add_const (Real.sin g*Real.cos g)).add i).const_mul c) using 1
  simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
  linear_combination -c * Real.sin_sq_add_cos_sq (g+x)

end DiscreteGeometry.PairedLinks
