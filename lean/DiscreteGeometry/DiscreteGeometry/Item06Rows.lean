import DiscreteGeometry.Plane.Iamond
import Mathlib.Tactic

/-! Exact re-readings of the arms of H. A frame consists of the initial
cell and the three neighbour maps p,q,k. The old row starts with p,q.
The arm at its first cell starts with k,p and that at its second with k,q.
Lengths count edges, including the attachment edge of an arm. -/
namespace DiscreteGeometry.Rows

variable {α : Type}

/-- Cells reached after one to n steps, excluding the initial index. -/
def ray (o : α) (p q : α → α) : ℕ → Set α
  | 0 => ∅
  | n+1 => insert (p o) (ray (p o) q p n)

def tip (o : α) (p q : α → α) : ℕ → α
  | 0 => o
  | n+1 => tip (p o) q p n

def fan (o : α) (p q k : α → α) (d a b : ℕ) : Set α :=
  insert o (ray o p q d ∪ ray o k p a ∪ ray (p o) k q b)

variable (o : α) (p q k : α → α)

/-- New row from M2 through M1 to the inner arm. Its far end and
penultimate cell correspond to i=b and i=b-1 respectively. -/
theorem inner (hp : Function.Involutive p) (hq : Function.Involutive q)
    (r a b i : ℕ) :
    insert (p (tip (p o) k q i)) (fan o p q k (r+2) a b) =
    insert (p (tip (q (p o)) q k (i+1)))
      (fan (q (p o)) q k p (b+1) r (a+1)) := by
  ext x
  simp only [fan, ray, tip, hp o, hq (p o), Set.mem_insert_iff, Set.mem_union]
  tauto

/-- New row from the first inner-arm cell through M1 and M0. -/
theorem outer (hp : Function.Involutive p) (hk : Function.Involutive k)
    (r a b i : ℕ) :
    insert (q (tip o k p i)) (fan o p q k (r+2) a (b+1)) =
    insert (q (tip (k (p o)) k p (i+2)))
      (fan (k (p o)) k p q (a+2) b (r+1)) := by
  ext x
  simp only [fan, ray, tip, hp o, hk (p o), Set.mem_insert_iff, Set.mem_union]
  tauto

/-- Prepend one row cell. The old inner singleton is now a bump at M2.
The right outer arm is carried along without changing its direction. -/
theorem prepend (hq : Function.Involutive q) (r a c : ℕ) :
    insert (q o) (fan o p q k (r+1) a 1 ∪ ray (tip o p q (r+1)) k q c) =
    insert (k (tip (q o) q p 2))
      (fan (q o) q p k (r+2) 0 a ∪ ray (tip (q o) q p (r+2)) k q c) := by
  ext x
  simp only [fan, ray, tip, hq o, Set.mem_insert_iff, Set.mem_union, Set.mem_empty_iff_false]
  tauto

/-- With m=r+4 the original inner arm at M_(m-2) is now a bump
at distance r on the new outer arm of length r+1. -/
theorem transfer (hp : Function.Involutive p) (hq : Function.Involutive q)
    (r b : ℕ) :
    insert (k (tip o p q (r+2)))
      (insert (p (tip (p o) k q b)) (fan o p q k (r+3) 0 b)) =
    insert (k (tip (q (p o)) p q r))
      (insert (p (tip (q (p o)) q k (b+1)))
        (fan (q (p o)) q k p (b+1) (r+1) 1)) := by
  rw [inner o p q k hp hq (r+1) 0 b b]
  rfl

open HullPlane

/-- Offsets for the three edge classes in the triangular tiling. -/
def step (u v : ℤ) (c : TCell) : TCell :=
  if c.2.2 = 0 then (c.1-u,c.2.1-v,1) else (c.1+u,c.2.1+v,0)

theorem step_twice (u v : ℤ) : Function.Involutive (step u v) := by
  rintro ⟨x,y,s⟩
  fin_cases s <;> simp [step]

theorem actual (c : TCell) (u v : ℤ)
    (h : (u,v) = (0,0) ∨ (u,v) = (1,0) ∨ (u,v) = (0,1)) :
    iamondGraph.Adj c (step u v c) := by
  rcases c with ⟨x,y,s⟩
  fin_cases s
  · apply upDown_adj
    simp [step, upDown]
    simp at h
    omega
  · apply upDown_adj'
    simp [step, upDown]
    simp at h
    omega

end DiscreteGeometry.Rows

namespace DiscreteGeometry.Rows

/-- Class counts on the original picture with m=2p, b=2h-1,
after attaching the class-3 cell. -/
def balanced (u v w : ℕ) : Prop :=
  u ≤ v+1 ∧ v ≤ u+1 ∧ v ≤ w+1 ∧ w ≤ v+1 ∧ u ≤ w+1 ∧ w ≤ u+1

theorem transfer_cases (p h : ℕ) (hm : 3 ≤ p) (hb : 2 ≤ h) :
    balanced (h+1) (p+h-2) (p+1) ↔
    (p = 3 ∧ (h = 2 ∨ h = 3 ∨ h = 4)) ∨
    (p = 4 ∧ (h = 3 ∨ h = 4)) := by
  unfold balanced
  omega

theorem transfer_index (m : ℕ) (hm : 6 ≤ m) (he : m % 2 = 0) :
    1 ≤ (m-4)/2 ∧ (m-4)/2 ≤ ((m-3)-1)/2 ∧
    2*((m-4)/2) = m-4 ∧ (m-3)%2 = 1 := by omega

end DiscreteGeometry.Rows

namespace DiscreteGeometry.Rows

/-- Twice the eventual count. The correction removes the odd unit
of the numerator exactly when n is divisible by four. -/
def leading (n : ℤ) : ℤ := if n%3 = 1 then 1 else 3

def linear (r : ℤ) : ℤ :=
  if r = 0 then 2 else if r = 1 then 9 else if r = 2 then 4
  else if r = 3 then 27 else if r = 4 then 2 else 29

def constant (r : ℤ) : ℤ :=
  if r = 0 then 5 else if r = 1 then 0 else if r = 2 then 6
  else if r = 3 then 4 else if r = 4 then 3 else 14

def correction (n : ℤ) : ℤ := if n%4 = 0 then 1 else 0

def twice (n : ℤ) : ℤ :=
  leading n * (n/6)^2 + linear (n%6)*(n/6) + constant (n%6) - correction n

def diff (f : ℤ → ℤ) (n : ℤ) : ℤ := f n - 2*f (n-6) + f (n-12)

theorem second_difference (n : ℤ) :
    diff twice n = 2*leading n - diff correction n := by
  unfold diff twice leading
  rw [show (n-6)%6 = n%6 by omega, show (n-12)%6 = n%6 by omega,
      show (n-6)%3 = n%3 by omega, show (n-12)%3 = n%3 by omega,
      show (n-6)/6 = n/6-1 by omega, show (n-12)/6 = n/6-2 by omega]
  ring

theorem periodic (n : ℤ) :
    diff twice n + diff twice (n-2) =
    2*leading n + 2*leading (n-2) := by
  rw [second_difference, second_difference]
  have h (j : ℤ) : correction (j-6) = correction (j-2) := by
    unfold correction
    rw [show (j-6)%4 = (j-2)%4 by omega]
  have p (j : ℤ) : correction (j-12) = correction j := by
    unfold correction
    rw [show (j-12)%4 = j%4 by omega]
  have q : correction (n-2-2) = correction n := by
    unfold correction
    rw [show (n-2-2)%4 = n%4 by omega]
  unfold diff
  rw [h n, h (n-2), p n, p (n-2), q]
  ring

theorem recurrence (f : ℤ → ℤ) (hf : ∀ j, 15 ≤ j → 2*f j = twice j)
    (n : ℤ) (hn : 32 ≤ n) :
    diff f n + diff f (n-2) = diff f (n-3) + diff f (n-5) := by
  have hd (j : ℤ) (hj : 27 ≤ j) : 2*diff f j = diff twice j := by
    unfold diff
    rw [← hf j (by omega), ← hf (j-6) (by omega), ← hf (j-12) (by omega)]
    ring
  have hp (j : ℤ) (hj : 29 ≤ j) :
      diff f j + diff f (j-2) = leading j + leading (j-2) := by
    have h := periodic j
    rw [← hd j (by omega), ← hd (j-2) (by omega)] at h
    omega
  rw [hp n (by omega), show n-5 = n-3-2 by omega, hp (n-3) (by omega)]
  unfold leading
  rw [show (n-3)%3 = n%3 by omega, show (n-3-2)%3 = (n-2)%3 by omega]

end DiscreteGeometry.Rows
