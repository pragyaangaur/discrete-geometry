import Mathlib

namespace DiscreteGeometry.GoriCounterexample

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
abbrev Vec := Fin 4 → ℤ
def vertices : Fin 8 → Vec :=
  ![![0,0,0,0], ![-9,-17,15,0], ![-5,-66,15,0], ![-7,-72,11,0],
    ![-3,-89,-35,0], ![-3,-89,-35,1], ![6,-97,-14,1], ![112,-97,-14,1]]

def det3 (x y z : Vec) (i j k : Fin 4) : ℤ :=
  x i * (y j * z k - y k * z j) - x j * (y i * z k - y k * z i)
    + x k * (y i * z j - y j * z i)
def det4 (w x y z : Vec) : ℤ :=
  w 0 * det3 x y z 1 2 3 - w 1 * det3 x y z 0 2 3
    + w 2 * det3 x y z 0 1 3 - w 3 * det3 x y z 0 1 2

abbrev Face := Fin 4 → Fin 8
def faces : List Face :=
  [![1,2,3,6], ![1,2,6,7], ![1,3,4,5], ![1,3,5,6], ![2,3,4,7],
   ![2,3,6,7], ![3,4,5,6], ![3,4,6,7], ![4,5,6,7]]

def side (f : Face) (j : Fin 8) : ℤ :=
  let u := vertices (f 0)
  det4 (vertices (f 1) - u) (vertices (f 2) - u)
    (vertices (f 3) - u) (vertices j - u)

def supporting (f : Face) : Bool :=
  (List.finRange 8).all fun i =>
    if (List.finRange 4).any (fun k => f k == i) then side f i == 0
    else decide (0 < side f 0 * side f i)

theorem signs : faces.all supporting = true := by decide +kernel

theorem distinct : (faces.map fun f => (List.finRange 4).map f).Nodup := by
  decide +kernel

theorem sorted : (faces.all fun f => decide
    (0 < f 0 ∧ f 0 < f 1 ∧ f 1 < f 2 ∧ f 2 < f 3)) = true := by decide +kernel

theorem coneVolumes : (faces.map fun f => |side f 0|) =
    [3866,77910,20660,19194,6958,37524,42262,370894,227794] := by decide +kernel

theorem total : (faces.map fun f => |side f 0|).sum = 807062 := by
  rw [coneVolumes]
  decide +kernel

def edgeSquare (i : Fin 7) : ℤ :=
  let v := vertices i.succ - vertices i.castSucc
  v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2

theorem lengths : (List.finRange 7).map edgeSquare =
    [595,2417,56,2421,1,586,11236] := by decide +kernel

def elem : ℕ → List ℕ → ℕ
  | 0, _ => 1
  | _+1, [] => 0
  | n+1, a::t => elem (n+1) t + a * elem n t

def weights : List ℕ := [13,30,4,30,13,100]

theorem spectralCoefficients :
    elem 3 weights = 341356 ∧ elem 1 weights * elem 5 weights = 5554536000 := by
  decide +kernel

theorem residual : elem 4 [25,50,8,50,25,106] = 29827500 := by decide +kernel

theorem trace :
    (595/13+2417/30+56/4+2421/30+586/13+11236/100 : ℝ)/3 = 369011/2925 := by
  norm_num

theorem spectralCap (x y : ℝ) (hs : x+y=341356) (hp : x*y=5554536000) :
    x < 324225 := by
  by_contra! h
  have hy : 0 < 324225-y := by linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr h) hy.le]

theorem signedCap (q x : ℝ) (hx : x < 324225)
    (h : q^2 ≤ (369011/2925 : ℝ)^3*x) : |q| < 806900 := by
  rw [abs_lt]
  constructor <;> nlinarith [sq_nonneg (q-806900),sq_nonneg (q+806900)]

theorem separation (v m t : ℝ) (ht : 200000 ≤ t)
    (hv : 807062*t ≤ v) (hm : m ≤ 806900*t + 29827500) :
    m < v := by linarith

/-- Adjacent weight exchange via a shear along the pair sum. -/
theorem exchange (a b x y : ℝ) (ha : 0 < a) (hb : 0 < b) :
    let t := (b-a)/(a+b)
    (x+t*(x+y))^2/b + (y-t*(x+y))^2/a = x^2/a + y^2/b := by
  dsimp
  field_simp
  ring

theorem wedge (t x y u v : ℝ) :
    (x+t*(x+u))*(v-t*(y+v)) - (y+t*(y+v))*(u-t*(x+u)) = x*v-y*u := by
  ring

theorem complete (a b c x y u v : ℝ) (hp : 0 < a+b)
    (hc : (a+b)*(b-c)=b^2+1) :
    c*(u^2+v^2) + 2*(x*v-y*u) ≤
      a*(x^2+y^2) + b*((x+u)^2+(y+v)^2) := by
  apply (mul_le_mul_iff_right₀ hp).mp
  nlinarith [sq_nonneg ((a+b)*x+b*u-v), sq_nonneg ((a+b)*y+b*v+u),
    congrArg (fun t : ℝ => t*(u^2+v^2)) hc]

def area (P : List (ℝ × ℝ)) : ℝ :=
  match P with
  | [] => 0
  | (x,y)::l => x*(l.map Prod.snd).sum-y*(l.map Prod.fst).sum+area l

noncomputable abbrev rate : ℝ := 4131/100
noncomputable abbrev b0 : ℝ := 4131/10000
noncomputable abbrev b1 : ℝ := 4065161/46680300
noncomputable abbrev b2 : ℝ := -41082573303/68343934100
noncomputable abbrev b3 : ℝ := -197049683954693/265895762445900
noncomputable abbrev b4 : ℝ := -537233177251512261/169088780933311300

theorem planar (a b c d e f g h i j : ℝ) :
    2*area [(a,b),(c,d),(e,f),(g,h),(i,j)] ≤
      rate*((a^2+b^2)/13+(c^2+d^2)/30+(e^2+f^2)/4+(g^2+h^2)/30+(i^2+j^2)/13+
        ((a+c+e+g+i)^2+(b+d+f+h+j)^2)/100) := by
  have t0 := complete (rate/13) b0 b1 a b (c+e+g+i) (d+f+h+j)
    (by norm_num [rate,b0]) (by norm_num [rate,b0,b1])
  have t1 := complete (rate/30) b1 b2 c d (e+g+i) (f+h+j)
    (by norm_num [rate,b1]) (by norm_num [rate,b1,b2])
  have t2 := complete (rate/4) b2 b3 e f (g+i) (h+j)
    (by norm_num [rate,b2]) (by norm_num [rate,b2,b3])
  have t3 := complete (rate/30) b3 b4 g h i j
    (by norm_num [rate,b3]) (by norm_num [rate,b3,b4])
  have t4 := mul_nonneg (show 0 ≤ rate/13+b4 by norm_num [rate,b4])
    (show 0 ≤ i^2+j^2 by positivity)
  simp only [area,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  unfold rate b0 at *
  linarith only [t0,t1,t2,t3,t4]

theorem cubic (X P m : ℝ) (hx : 0 ≤ X) (hp : 0 ≤ P)
    (hm : X+P ≤ 3*m) : X*P^2 ≤ 4*m^3 := by
  have h : 4*(X+P)^3-27*X*P^2=(2*X-P)^2*(X+4*P) := by ring
  have h1 := pow_le_pow_left₀ (by positivity : 0 ≤ X+P) hm 3
  nlinarith [show 0 ≤ (2*X-P)^2*(X+4*P) by positivity]

theorem projected (X P u A : ℝ) (hx : 0 ≤ X) (hp : 0 ≤ P)
    (h : X+P ≤ 3*(369011/2925 : ℝ)) (hu : u^2 ≤ 190*X)
    (ha : 2*|A| ≤ rate*P) : |u*A| < 806900 := by
  have hc := cubic X P _ hx hp h
  have ha2 : 4*A^2 ≤ rate^2*P^2 := by
    have h2 := pow_le_pow_left₀ (by positivity : 0 ≤ 2*|A|) ha 2
    rw [mul_pow, sq_abs, mul_pow] at h2
    linarith
  have hv := mul_le_mul hu ha2 (by positivity) (by positivity)
  unfold rate at hv
  rw [abs_lt]
  constructor <;> nlinarith [sq_nonneg (u*A-806900),sq_nonneg (u*A+806900)]


theorem weighted (a b c d e f : ℝ) :
    (a+b+c+d+e+f)^2 ≤ 190*(a^2/13+b^2/30+c^2/4+d^2/30+e^2/13+f^2/100) := by
  let m := (a+b+c+d+e+f)/190
  have h : 0 ≤ (a-13*m)^2/13+(b-30*m)^2/30+(c-4*m)^2/4+(d-30*m)^2/30+
      (e-13*m)^2/13+(f-100*m)^2/100 := by positivity
  unfold m at h
  linarith

def triple (x y z : Fin 6 → ℝ) (i j k : Fin 6) : ℝ :=
  x i*(y j*z k-y k*z j)-x j*(y i*z k-y k*z i)+x k*(y i*z j-y j*z i)

noncomputable def energy (x : Fin 6 → ℝ) : ℝ :=
  x 0^2/13 + x 1^2/30 + x 2^2/4 + x 3^2/30 + x 4^2/13 + x 5^2/100
def rowSum (x : Fin 6 → ℝ) : ℝ := x 0+x 1+x 2+x 3+x 4+x 5
def plane (y z : Fin 6 → ℝ) : ℝ :=
  area [(y 0,z 0),(y 1,z 1),(y 2,z 2),(y 3,z 3),(y 4,z 4)]

theorem planeBound (y z : Fin 6 → ℝ) (hy : rowSum y = 0) (hz : rowSum z = 0) :
    2*|plane y z| ≤ rate*(energy y+energy z) := by
  have h := planar (y 0) (z 0) (y 1) (z 1) (y 2) (z 2) (y 3) (z 3) (y 4) (z 4)
  have k := planar (z 0) (y 0) (z 1) (y 1) (z 2) (y 2) (z 3) (y 3) (z 4) (y 4)
  have e : y 5 = -(y 0+y 1+y 2+y 3+y 4) := by unfold rowSum at hy; linarith
  have f : z 5 = -(z 0+z 1+z 2+z 3+z 4) := by unfold rowSum at hz; linarith
  unfold energy plane
  rw [e,f]
  simp only [area,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at h k ⊢
  rcases le_total 0 (area [(y 0,z 0),(y 1,z 1),(y 2,z 2),(y 3,z 3),(y 4,z 4)]) with h0 | h0
  · simp only [area,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at h0
    rw [abs_of_nonneg h0]
    linarith only [h]
  · simp only [area,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at h0
    rw [abs_of_nonpos h0]
    linarith only [k]

def signed (x y z : Fin 6 → ℝ) : ℝ :=
  triple x y z 0 1 2 +
  triple x y z 0 1 3 +
  triple x y z 0 1 4 +
  triple x y z 0 1 5 +
  triple x y z 0 2 3 +
  triple x y z 0 2 4 +
  triple x y z 0 2 5 +
  triple x y z 0 3 4 +
  triple x y z 0 3 5 +
  triple x y z 0 4 5 +
  triple x y z 1 2 3 +
  triple x y z 1 2 4 +
  triple x y z 1 2 5 +
  triple x y z 1 3 4 +
  triple x y z 1 3 5 +
  triple x y z 1 4 5 +
  triple x y z 2 3 4 +
  triple x y z 2 3 5 +
  triple x y z 2 4 5 +
  triple x y z 3 4 5

theorem factor (x y z : Fin 6 → ℝ) (hy : rowSum y = 0) (hz : rowSum z = 0) :
    signed x y z = rowSum x * plane y z := by
  have e : y 5 = -(y 0+y 1+y 2+y 3+y 4) := by unfold rowSum at hy; linarith
  have f : z 5 = -(z 0+z 1+z 2+z 3+z 4) := by unfold rowSum at hz; linarith
  unfold signed triple rowSum plane
  rw [e,f]
  simp only [area,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  ring

theorem six (x y z : Fin 6 → ℝ) (hy : rowSum y=0) (hz : rowSum z=0)
    (h : energy x + (energy y + energy z) ≤ 3*(369011/2925 : ℝ)) :
    |signed x y z| < 806900 := by
  rw [factor x y z hy hz]
  exact projected (energy x) (energy y+energy z) _ _ (by unfold energy; positivity)
    (by unfold energy; positivity) h (weighted (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) (planeBound y z hy hz)

end DiscreteGeometry.GoriCounterexample
