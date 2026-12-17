import DiscreteGeometry.Item20Refutation

namespace DiscreteGeometry.GoriCounterexample

noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096

theorem givens (x y : ℝ) : ∃ a b : ℝ, a^2+b^2 = 1 ∧ a*y-b*x = 0 := by
  by_cases h : x^2+y^2=0
  · exact ⟨1,0,by norm_num,by nlinarith [sq_nonneg x]⟩
  let r := Real.sqrt (x^2+y^2)
  have hr : r^2 = x^2+y^2 := Real.sq_sqrt (by positivity)
  have hp : r ≠ 0 := by intro he; rw [he] at hr; exact h (by linarith)
  refine ⟨x/r,y/r,?_,?_⟩
  · field_simp
    nlinarith
  · ring

def mix (a b : ℝ) (x y : Fin 6 → ℝ) : Fin 6 → ℝ := fun i => a*x i+b*y i

theorem mixSum (a b : ℝ) (x y : Fin 6 → ℝ) :
    rowSum (mix a b x y) = a*rowSum x+b*rowSum y := by
  unfold rowSum mix
  ring

theorem mixEnergy (a b : ℝ) (x y : Fin 6 → ℝ) (h : a^2+b^2=1) :
    energy (mix a b x y)+energy (mix a (-b) y x)=energy x+energy y := by
  simp only [mix,energy]
  have t := congrArg (fun w : ℝ => w * (energy x+energy y)) h
  simp only [energy] at t
  linear_combination t

theorem mixTriple (a b : ℝ) (x y z : Fin 6 → ℝ) (h : a^2+b^2=1)
    (i j k : Fin 6) :
    triple (mix a b x y) (mix a (-b) y x) z i j k = triple x y z i j k := by
  unfold triple mix
  linear_combination (x i*(y j*z k-y k*z j)-x j*(y i*z k-y k*z i)+x k*(y i*z j-y j*z i))*h

theorem mixSigned (a b : ℝ) (x y z : Fin 6 → ℝ) (h : a^2+b^2=1) :
    signed (mix a b x y) (mix a (-b) y x) z = signed x y z := by
  simp only [signed, mixTriple a b x y z h]

theorem anyFrame (x y z : Fin 6 → ℝ)
    (h : energy x + (energy y + energy z) ≤ 3*(369011/2925 : ℝ)) :
    |signed x y z| < 806900 := by
  obtain ⟨a,b,hab,hb⟩ := givens (rowSum x) (rowSum y)
  let u := mix a b x y
  let v := mix a (-b) y x
  obtain ⟨c,d,hcd,hd⟩ := givens (rowSum u) (rowSum z)
  let p := mix c d u z
  let q := mix c (-d) z u
  have ev : rowSum v = 0 := by unfold v; rw [mixSum]; linarith
  have eq : rowSum q = 0 := by unfold q; rw [mixSum]; linarith
  have en : energy p + (energy q + energy v) ≤ 3*(369011/2925 : ℝ) := by
    have e₁ : energy u + energy v = energy x + energy y := mixEnergy a b x y hab
    have e₂ : energy p + energy q = energy u + energy z := mixEnergy c d u z hcd
    linarith
  have e : signed p q v = -signed x y z := by
    calc
      signed p q v = signed u z v := mixSigned c d u z v hcd
      _ = -signed u v z := by unfold signed triple; ring
      _ = -signed x y z := by rw [show signed u v z = _ from mixSigned a b x y z hab]
  simpa only [e, abs_neg] using six p q v eq ev en

structure Step where
  w : ℝ
  pos : 0 < w
  v : Fin 3 → ℝ

def cost (l : List Step) (i : Fin 3) : ℝ :=
  (l.map (fun s => (s.v i)^2/s.w)).sum

def coord (l : List Step) (i : Fin 3) : ℝ := (l.map (fun s => s.v i)).sum

def pairArea (i j : Fin 3) : List Step → ℝ
  | [] => 0
  | s::l => s.v i * coord l j - s.v j * coord l i + pairArea i j l

/-- Expansion of the sum of increasing triple determinants at the first column. -/
def volumeSum : List Step → ℝ
  | [] => 0
  | s::l => s.v 0 * pairArea 1 2 l + s.v 1 * pairArea 2 0 l +
            s.v 2 * pairArea 0 1 l + volumeSum l

structure Equivalent (l m : List Step) : Prop where
  len : ∀ i, cost l i = cost m i
  co : ∀ i, coord l i = coord m i
  ar : ∀ i j, pairArea i j l = pairArea i j m
  vol : volumeSum l = volumeSum m

theorem prepend (s : Step) {l m : List Step} (h : Equivalent l m) :
    Equivalent (s::l) (s::m) := by
  constructor
  · intro i
    simp only [cost,List.map_cons,List.sum_cons]
    exact congrArg (_ + ·) (h.len i)
  · intro i
    simp only [coord,List.map_cons,List.sum_cons]
    exact congrArg (_ + ·) (h.co i)
  · intro i j
    simp only [pairArea,h.co,h.ar]
  · simp only [volumeSum,h.ar,h.vol]

def turn (s t : Step) : ℝ := (t.w-s.w)/(s.w+t.w)
def leftStep (s t : Step) : Step :=
  ⟨t.w,t.pos,fun i => s.v i+turn s t*(s.v i+t.v i)⟩
def rightStep (s t : Step) : Step :=
  ⟨s.w,s.pos,fun i => t.v i-turn s t*(s.v i+t.v i)⟩

theorem swapSteps (s t : Step) (l : List Step) :
    Equivalent (s::t::l) (leftStep s t::rightStep s t::l) := by
  constructor
  · intro i
    simp only [cost,List.map_cons,List.sum_cons,leftStep,rightStep,turn]
    rw [← add_assoc,← add_assoc]
    exact congrArg (· + _) (exchange s.w t.w (s.v i) (t.v i) s.pos t.pos).symm
  · intro i
    simp only [coord,List.map_cons,List.sum_cons,leftStep,rightStep]
    ring
  · intro i j
    simp only [pairArea,coord,List.map_cons,List.sum_cons,leftStep,rightStep]
    ring
  · simp only [volumeSum,pairArea,coord,leftStep,rightStep]
    ring

theorem reorder {a b : List ℝ} (p : a.Perm b) (l : List Step) (e : l.map Step.w = a) :
    ∃ m : List Step, m.map Step.w = b ∧ Equivalent l m := by
  induction p generalizing l with
  | nil =>
    exact ⟨l,e,⟨fun _ => rfl,fun _ => rfl,fun _ _ => rfl,rfl⟩⟩
  | cons x p ih =>
    cases l with
    | nil => simp at e
    | cons s l =>
      simp only [List.map_cons,List.cons.injEq] at e
      obtain ⟨m,em,h⟩ := ih l e.2
      exact ⟨s::m,by rw [List.map_cons,e.1,em],prepend s h⟩
  | swap x y t =>
    match l with
    | [] => simp at e
    | [_] => simp at e
    | s::u::l =>
      simp only [List.map_cons,List.cons.injEq] at e
      exact ⟨leftStep s u::rightStep s u::l,by
        simp only [List.map_cons,leftStep,rightStep,e.1,e.2.1,e.2.2],swapSteps s u l⟩
  | trans p q ih ij =>
    obtain ⟨m,em,h⟩ := ih l e
    obtain ⟨n,en,k⟩ := ij m em
    exact ⟨n,en,⟨fun i => (h.len i).trans (k.len i),fun i => (h.co i).trans (k.co i),
      fun i j => (h.ar i j).trans (k.ar i j),h.vol.trans k.vol⟩⟩

def row6 (a b c d e f : Step) (i : Fin 3) : Fin 6 → ℝ :=
  ![a.v i,b.v i,c.v i,d.v i,e.v i,f.v i]

theorem expandSix (a b c d e f : Step) :
    volumeSum [a,b,c,d,e,f] =
      signed (row6 a b c d e f 0) (row6 a b c d e f 1) (row6 a b c d e f 2) := by
  simp [volumeSum,pairArea,coord,signed,triple,row6]
  ring

theorem sortedBound (m : List Step) (hm : m.map Step.w = [13,30,4,30,13,100])
    (h : cost m 0 + (cost m 1 + cost m 2) ≤ 3*(369011/2925 : ℝ)) :
    |volumeSum m| < 806900 := by
  match m with
  | [a,b,c,d,e,f] =>
    simp only [List.map_cons,List.cons.injEq,List.map_nil] at hm
    obtain ⟨ha,hb,hc,hd,he,hf,_⟩ := hm
    have E (i : Fin 3) : cost [a,b,c,d,e,f] i = energy (row6 a b c d e f i) := by
      simp [cost,energy,row6,ha,hb,hc,hd,he,hf]
      ring
    rw [expandSix]
    apply anyFrame
    simpa only [E] using h
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | [_,_,_,_,_] | _::_::_::_::_::_::_::_ =>
    simp at hm

theorem arbitraryOrder (l : List Step) (p : (l.map Step.w).Perm [13,30,4,30,13,100])
    (h : cost l 0 + (cost l 1 + cost l 2) ≤ 3*(369011/2925 : ℝ)) :
    |volumeSum l| < 806900 := by
  obtain ⟨m,hm,r⟩ := reorder p l rfl
  rw [r.vol]
  apply sortedBound m hm
  simpa only [r.len] using h

def lenSq (s : Step) : ℝ := s.v 0^2+s.v 1^2+s.v 2^2

theorem costIdentity (l : List Step) :
    cost l 0 + (cost l 1 + cost l 2) = (l.map fun s => lenSq s / s.w).sum := by
  induction l with
  | nil => simp [cost]
  | cons s l ih =>
    simp only [cost,List.map_cons,List.sum_cons,lenSq] at ih ⊢
    rw [add_div,add_div]
    linarith

def data6 : List (ℝ × ℝ) :=
  [(13,595),(30,2417),(4,56),(30,2421),(13,586),(100,11236)]

/-- The signed bound for arbitrary vectors, with the six pairs of weights
and squared length caps presented in any order. -/
theorem prescribed (l : List (Step × ℝ))
    (p : (l.map fun x => (x.1.w,x.2)).Perm data6)
    (h : ∀ x ∈ l, lenSq x.1 ≤ x.2) :
    |volumeSum (l.map Prod.fst)| < 806900 := by
  apply arbitraryOrder
  · simpa [List.map_map,Function.comp_def,data6] using p.map Prod.fst
  rw [costIdentity,List.map_map]
  have e := (p.map (fun t => t.2/t.1)).sum_eq
  simp only [List.map_map,Function.comp_def] at e ⊢
  calc
    _ ≤ (l.map fun x => x.2/x.1.w).sum := by
      exact List.sum_le_sum (fun x hx =>
        div_le_div_of_nonneg_right (h x hx) x.1.pos.le)
    _ = _ := by rw [e]; norm_num [data6]

end
end DiscreteGeometry.GoriCounterexample
