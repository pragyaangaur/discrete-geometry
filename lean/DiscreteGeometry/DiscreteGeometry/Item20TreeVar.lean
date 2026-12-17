import Mathlib

namespace DiscreteGeometry.TreeVar

abbrev Vec := ℝ × ℝ × ℝ
def dot (u v : Vec) := u.1*v.1 + u.2.1*v.2.1 + u.2.2*v.2.2
def cross (u v : Vec) : Vec :=
  (u.2.1*v.2.2-u.2.2*v.2.1, u.2.2*v.1-u.1*v.2.2, u.1*v.2.1-u.2.1*v.1)
def scale (r : ℝ) (v : Vec) : Vec := (r*v.1,r*v.2.1,r*v.2.2)

structure Data where
  D : Vec
  Y : Vec

def join (a b : Data) : Data := ⟨a.D+b.D, a.Y+b.Y+cross a.D b.D⟩
def H (a : Data) := dot a.D a.Y
def pay (a : Data) (x z : Vec) := dot x a.Y + dot z a.D
def P (a b : Data) := dot a.Y b.D
def Q (a b : Data) := dot a.D b.Y
noncomputable def cost (p q : ℝ) := (|p|+|q|+|p+q|)/2
noncomputable def charge (a b : Data) := cost (P a b) (Q a b)
noncomputable def chooseSign (p : ℝ) := if 0 ≤ p then (1:ℝ) else -1

theorem sign_eq (p : ℝ) : chooseSign p*p=|p| := by
  unfold chooseSign
  split
  · next h => simp [abs_of_nonneg h]
  · next h => simp [abs_of_neg (lt_of_not_ge h)]

theorem sign_le (a p : ℝ) : chooseSign a*p ≤ |p| := by
  unfold chooseSign
  split <;> simp only [one_mul, neg_mul]
  · exact le_abs_self _
  · exact neg_le_abs _

theorem support (p q : ℝ) :
    ∃ α β : ℝ, α*p+β*q=cost p q ∧ ∀ u v : ℝ, α*u+β*v ≤ cost u v := by
  refine ⟨(chooseSign p+chooseSign (p+q))/2,(chooseSign q+chooseSign (p+q))/2,?_,?_⟩
  · unfold cost
    linarith only [sign_eq p, sign_eq q, sign_eq (p+q)]
  · intro u v
    unfold cost
    linarith only [sign_le p u,sign_le q v,sign_le (p+q) (u+v)]

theorem merge (a b : Data) : H (join a b)=H a+H b+P a b+Q a b := by
  simp [H,join,P,Q,dot,cross]
  ring

theorem left (a b : Data) (x z : Vec) (α β : ℝ) :
    pay (join a b) x z + α*P a b+β*Q a b =
    pay a (x+scale α b.D) (z+scale β b.Y+cross b.D x) + pay b x z := by
  simp [pay,join,P,Q,dot,cross,scale]
  ring

theorem right (a b : Data) (x z : Vec) (α β : ℝ) :
    pay (join a b) x z + α*P a b+β*Q a b =
    pay b (x+scale β a.D) (z+scale α a.Y+cross x a.D) + pay a x z := by
  simp [pay,join,P,Q,dot,cross,scale]
  ring

inductive Tree
  | step (weight : ℝ) (v : Vec)
  | node (l r : Tree)

def data : Tree → Data
  | .step _ v => ⟨v,0⟩
  | .node l r => join (data l) (data r)

noncomputable def total : Tree → ℝ
  | .step _ _ => 0
  | .node l r => total l + total r + charge (data l) (data r)

variable (adm : Tree → Data → Prop)

def TwoBlock : Prop :=
  ∀ l r a b, adm l a → adm r b → ∀ x z, ∃ c, adm (.node l r) c ∧
    |H a|+|H b|+charge a b+pay (join a b) x z ≤ |H c|+pay c x z

theorem recursive (base : ∀ w v, adm (.step w v) ⟨v,0⟩)
    (two : TwoBlock adm) (t : Tree) (x z : Vec) :
    ∃ c, adm t c ∧ total t+pay (data t) x z ≤ |H c|+pay c x z := by
  induction t generalizing x z with
  | step w v =>
    refine ⟨⟨v,0⟩,base w v,?_⟩
    simp [total,data]
  | node l r il ir =>
    obtain ⟨α,β,eq,le⟩ := support (P (data l) (data r)) (Q (data l) (data r))
    obtain ⟨a,ha,la⟩ := il (x+scale α (data r).D)
      (z+scale β (data r).Y+cross (data r).D x)
    obtain ⟨b,hb,lb⟩ := ir (x+scale β a.D) (z+scale α a.Y+cross x a.D)
    obtain ⟨c,hc,lc⟩ := two l r a b ha hb x z
    refine ⟨c,hc,?_⟩
    rw [total,data]
    unfold charge at lc ⊢
    linarith only [eq,le (P a b) (Q a b),la,lb,lc,
      left (data l) (data r) x z α β,left a (data r) x z α β,
      right a (data r) x z α β,right a b x z α β]

theorem closed (base : ∀ w v, adm (.step w v) ⟨v,0⟩)
    (two : TwoBlock adm) (t : Tree) (B : ℝ)
    (bound : ∀ c, adm t c → |H c| ≤ B) : total t ≤ B := by
  obtain ⟨c,hc,h⟩ := recursive adm base two t 0 0
  simp [pay,dot] at h
  exact h.trans (bound c hc)

theorem absolute (p q : ℝ) : |p+q| ≤ cost p q := by
  unfold cost
  linarith [abs_add_le p q]

theorem total_ge (t : Tree) : |H (data t)| ≤ total t := by
  induction t with
  | step w v => simp [data,H,dot,total]
  | node l r il ir =>
    rw [data,total,merge]
    generalize data l = a at *
    generalize data r = b at *
    rw [add_assoc (H a+H b)]
    exact (abs_add_le _ _).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add il ir)) (absolute _ _))

end DiscreteGeometry.TreeVar
