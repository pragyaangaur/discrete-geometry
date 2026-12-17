import DiscreteGeometry.Item20Continuous
import DiscreteGeometry.Item20Higher

/- Arithmetic supplement to Paper 125. The facet sums and corner estimates
   are inputs. Run with lake env lean CurveSupplement.lean. -/
namespace DiscreteGeometry.CurveSupplement

-- r is the shrink factor in billionths. b is the side bound in 1/100000.
-- The cost bounds are in millionths, with a further multiplier q/z.
def feasible (m r b c t q z : ℕ) : Bool :=
  let L := r*b*m
  let D := L-2*10^14
  decide (0 < r ∧ r < 10^9 ∧ 2*10^14 < L ∧ 0 < z ∧
    L*q*t < D*z*10^6 ∧
    10^9*L*q*c ≤ (10^9-r)*m*D*z*10^6)

-- Compare the scaled volume to the open bound after squaring.
def direct (d n a e total m r b c t : ℕ) : Bool :=
  feasible m r b c t 1 1 &&
  decide ((a*100000^(d/2)*(10^9*10^6*n)^d)^2 <
    (total*e*314159^(d/2)*r^d)^2*d^d)

theorem six : direct 6 94 8 15 Continuous.total6
    1307 999822372 1063 198563 7021 = true := by decide +kernel
theorem seven : direct 7 60 1 6 Continuous.total7
    378 998348147 1666 425625 13347 = true := by decide +kernel
theorem eight : direct 8 48 16 105 Higher.total8
    761 998831746 2083 776450 26545 = true := by decide +kernel
theorem nine : direct 9 45 1 24 Higher.total9
    1024 998838853 2222 1084351 33681 = true := by decide +kernel
theorem ten : direct 10 44 32 945 Higher.total10
    799 998190059 2272 1284863 35024 = true := by decide +kernel

-- If x is cos(half turn) before lifting, compare squared cosines.
theorem cost (x y : ℝ) (hy : 0 ≤ y) (he : 11*y^2 = 10*x^2+1) :
    11*(1-y) ≤ 10*(1-x) := by
  nlinarith [sq_nonneg (x-1)]

theorem eleven : feasible 43129 999966280 2000 1596027 42300 10 11 = true ∧
    1000000025^10*100000^5*(10^9)^11 <
    Higher.closedTotal*120*(10*314159)^5*999966280^11 := by decide +kernel

#print axioms six
#print axioms seven
#print axioms eight
#print axioms nine
#print axioms ten
#print axioms cost
#print axioms eleven
end DiscreteGeometry.CurveSupplement
