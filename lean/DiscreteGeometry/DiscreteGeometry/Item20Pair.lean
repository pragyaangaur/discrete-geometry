import Mathlib

namespace DiscreteGeometry.PairSix

open Matrix
abbrev V := Fin 3 → ℝ

theorem gradient (h b p q : V) :
    h ⬝ᵥ ((h + b ⨯₃ p) ⨯₃ (h + b ⨯₃ p + b ⨯₃ q)) =
      (h ⬝ᵥ b) * (b ⬝ᵥ p ⨯₃ q) := by
  rw [map_add, cross_self, zero_add, map_add crossProduct, LinearMap.add_apply,
      dotProduct_add, dot_self_cross, zero_add, cross_cross_eq_smul_sub_smul',
      dot_self_cross, zero_smul, sub_zero, dotProduct_smul, smul_eq_mul,
      triple_product_permutation b, triple_product_permutation p, mul_comm, dotProduct_comm _ q]

theorem projected (b x y z : V) :
    b ⬝ᵥ ((x+y) ⨯₃ (y+z)) = b ⬝ᵥ (x ⨯₃ y + x ⨯₃ z + y ⨯₃ z) := by
  simp only [map_add, LinearMap.add_apply, cross_self, add_zero, add_assoc]

theorem restored (x y z h b : V) (r s t : ℝ)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hx : x = r • h)
    (hy : y = s • (h + b ⨯₃ (x+y)))
    (hz : z = t • (h + b ⨯₃ (x+y) + b ⨯₃ (y+z)))
    (ha : 0 ≤ h ⬝ᵥ b) (hn : 0 ≤ b ⬝ᵥ (x ⨯₃ y + x ⨯₃ z + y ⨯₃ z)) :
    0 ≤ x ⬝ᵥ y ⨯₃ z := by
  have id : ∀ a c d : V, (r • a) ⬝ᵥ ((s • c) ⨯₃ (t • d)) =
      r * (s * (t * (a ⬝ᵥ c ⨯₃ d))) := by
    intro a c d
    simp only [map_smul, LinearMap.smul_apply, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  have e := id h (h + b ⨯₃ (x+y)) (h + b ⨯₃ (x+y) + b ⨯₃ (y+z))
  rw [← hz, ← hy, ← hx, gradient, projected] at e
  rw [e]
  exact mul_nonneg hr (mul_nonneg hs (mul_nonneg ht (mul_nonneg ha hn)))

theorem block (b c d : V) :
    (b+c+d) ⬝ᵥ (b ⨯₃ c + b ⨯₃ d + c ⨯₃ d) = b ⬝ᵥ c ⨯₃ d := by
  simp only [add_dotProduct, dotProduct_add, dot_self_cross, dot_cross_self,
    add_zero, zero_add]
  rw [triple_product_permutation c, ← cross_anticomm c d, dotProduct_neg,
    triple_product_permutation d, add_neg_cancel, zero_add]

theorem dominance (a b c d s t u v : ℝ)
    (hs : 0 < s) (ht : 0 < t) (hbd : b ≤ d)
    (h : t*(u-v) < c-a) :
    s*a+t*b+s*t*u < s*c+t*d+s*t*v := by
  linarith [mul_lt_mul_of_pos_left h hs, mul_le_mul_of_nonneg_left hbd ht.le]

theorem reversal (a b c : ℝ) (h : a+b-c ≤ a+b+c) : 0 ≤ c := by linarith

theorem average (a b m : ℝ) (hp : a+b ≤ m) (hm : a-b ≤ m) : a ≤ m := by
  linarith

theorem transverse (w x y : V) :
    (w ⨯₃ x) ⬝ᵥ (w ⨯₃ x) - (w ⨯₃ y) ⬝ᵥ (w ⨯₃ y) =
      (w ⬝ᵥ w) * (x ⬝ᵥ x - y ⬝ᵥ y) - ((w ⬝ᵥ x)^2 - (w ⬝ᵥ y)^2) := by
  rw [cross_dot_cross, cross_dot_cross, dotProduct_comm x w, dotProduct_comm y w]
  ring

end DiscreteGeometry.PairSix
