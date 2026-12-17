import Mathlib.Tactic

/-! Numeric parts of the four-leaf classification. The two vertex lists use
axial lattice coordinates. Polygon containment is checked separately. -/
namespace DiscreteGeometry.Bridges

def cross (p q : ℤ × ℤ) : ℤ := p.1*q.2-p.2*q.1

def walk (p : ℤ × ℤ) : List (ℤ × ℤ) → ℤ
  | [] => 0
  | q :: tail => cross p q + walk q tail

def psi4 (x y k i : ℤ) : ℤ :=
  4*(x+y+k+1 + x*y+y*k+x*k) - (x+y+k)^2 + 1 - i^2

theorem odd_obstruction (a b : ℤ) :
    psi4 (a+b+1) (b+1) (a+1) 0 =
    4*(1 + walk (0,0) [(1,0),(0,a+1),(-b,a+b+2),(-b-1,a+b+2),
        (-b-1,a+b+1),(-1,1),(0,0)]) := by
  simp only [psi4, walk, cross]
  ring

theorem even_obstruction (a b : ℤ) :
    psi4 (a+1) (a+b+1) (b+3) (-2) =
    4*(1 + walk (-1,0) [(a,-a),(a+b+1,-a-1),(a+b+1,1-a),
        (1,1),(-1,1),(-1,0)]) := by
  simp only [psi4, walk, cross]
  ring

theorem odd_density (m l r u v d x : ℤ)
    (size : m = l+r+u+v+d) (bound : 2*x < m-3)
    (count : (l-1)+(r-1)+(u-1)+(v-1)+(d+1) ≤ 2*x) :
    False := by omega

theorem even_density (m l r u v d k : ℤ)
    (size : m = l+r+u+v+d) (bound : 2*k < m-3)
    (count : (l-1)+(r-1)+(u+1)+(v+1)+(d-2) ≤ 2*k) :
    False := by omega

theorem imbalance (x y k : ℤ) :
    psi4 x y k (-3) + 8 = psi4 x y k (-1) := by
  unfold psi4
  ring

end DiscreteGeometry.Bridges
