import FiniteGeometry.ScatteredPacking
import Mathlib.Data.ZMod.Basic

open Finset
namespace FiniteGeometry.BinaryScattered
set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev Point := ZMod 273

def baseLine : Finset Point :=
  {39,59,78,83,89,91,118,125,156,166,178,181,182,199,227,236,250}

def baseSet : Finset Point :=
  {0,1,6,11,12,14,16,22,37,39,40,45,50,51,53,55,61,76,78,79,84,89,90,92,94,
    100,115,117,118,123,128,129,131,133,139,154,156,157,162,167,168,170,172,
    178,193,195,196,201,206,207,209,211,217,232,234,235,240,245,246,248,250,
    256,271}

def phi (p : Point) : Point := 24+8*p

def orbit (i : Fin 4) : Finset Point :=
  baseSet.image (fun p => phi^[i.val] p)

def baer : Finset Point :=
  {4,17,30,43,56,69,82,95,108,121,134,147,160,173,186,199,212,225,238,251,264}

def line (l : Point) : Finset Point :=
  baseLine.image (fun p => p+l)

theorem line_card (l : Point) : (line l).card = 17 := by
  rw [line,card_image_of_injective]
  · decide
  · exact add_left_injective l

theorem orbit_card (i : Fin 4) : (orbit i).card = 63 := by
  fin_cases i <;> decide

theorem orbit_disjoint : ∀ i j : Fin 4, i ≠ j → Disjoint (orbit i) (orbit j) := by
  decide

theorem orbit_compl : ((univ.biUnion orbit)ᶜ : Finset Point) = baer := by decide

theorem baer_card : baer.card = 21 := by decide


/-- Polynomial multiplication modulo x^12+x^6+x^4+x+1 in bit representation. -/
def step (a : ℕ) : ℕ :=
  if a.testBit 11 then (a <<< 1) ^^^ 4179 else a <<< 1

def mulAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | k+1, a, b, acc =>
      mulAux k (step a) (b >>> 1) (if b.testBit 0 then acc ^^^ a else acc)

def mul (a b : ℕ) : ℕ := mulAux 12 a b 0

def powAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | k+1, a, e, acc =>
      powAux k (mul a a) (e >>> 1) (if e.testBit 0 then mul acc a else acc)

def omegaPower (e : ℕ) : ℕ := powAux 12 2 e 1

def basis : List ℕ := [1,937,1198,2,1874,2396]

def spanVector (x : ℕ) : ℕ :=
  ((List.range 6).foldl (fun a i => if x.testBit i then a ^^^ basis[i]! else a) 0)

def exponents : List ℕ := [0,585,1755,1170,3510,2340,2925,1,2159,2245,84,37,1498,2313,2429,586,2083,2744,622,2830,3014,669,2898,1756,4068,89,3914,3253,1839,4000,1792,1171,3599,2668,3415,3329,3483,1207,1254,3511,1660,3547,1728,3594,1574,1844,913,2341,2424,558,3838,674,2377,404,490,2926,2962,3009,1259,1143,1075,328,989]

theorem basis_from_powers : basis =
    [1,omegaPower 585,omegaPower 1170,2,omegaPower 586,omegaPower 1171] := by
  decide

theorem primitive_order_checks :
    omegaPower 4095 = 1 ∧ omegaPower 1365 ≠ 1 ∧ omegaPower 819 ≠ 1 ∧
    omegaPower 585 ≠ 1 ∧ omegaPower 315 ≠ 1 := by decide

theorem span_exponents :
    (List.range 63).map (fun i => spanVector (i+1)) = exponents.map omegaPower := by
  decide

theorem exponents_project :
    (exponents.map (fun e => (e : Point))).toFinset = baseSet := by decide


theorem span_independent : ((List.range 64).map spanVector).Nodup := by decide

theorem trace_line_checks :
    ([39,59,78,83,89,91,118,125,156,166,178,181,182,199,227,236,250] : List ℕ).all
      (fun e => omegaPower e ^^^ omegaPower ((16*e)%4095) ^^^ omegaPower ((256*e)%4095) == 0) = true := by
  decide

theorem baer_as_coset : baer = (univ : Finset (Fin 21)).image (fun i =>
    (4 + 13 * (i.val : Point))) := by decide

theorem orbit_period : baseSet.image (fun p => phi^[4] p) = baseSet := by decide

end FiniteGeometry.BinaryScattered
