import Mathlib

/-! Arithmetic of the Eisenstein frames for the hexagon correspondence. -/
namespace DiscreteGeometry.HexFrames

abbrev L := ℤ × ℤ × ℤ × ℤ

def mul (x y : L) : L :=
  let (a,b,c,d) := x
  let (f,g,h,k) := y
  (a*f-b*g-c*(h+k)-d*k, a*g+b*f+b*g+c*k-d*h,
   a*h-b*k+c*(f+g)+d*g, a*k+b*h+b*k-c*g+d*f)

def adj (x : L) : L := (x.1+x.2.1,-x.2.1,-x.2.2.1,-x.2.2.2)

def N (x : L) : ℤ :=
  let (a,b,c,d) := x
  a^2+a*b+b^2+c^2+c*d+d^2

def tr (x : L) : ℤ := 2*x.1+x.2.1

def scale (a : ℤ) (x : L) : L :=
  (a*x.1,a*x.2.1,a*x.2.2.1,a*x.2.2.2)

def discr (x : L) := 4*N x - (tr x)^2

lemma assoc (x y z : L) : mul (mul x y) z = mul x (mul y z) := by
  simp [mul]
  repeat' first | apply And.intro | ring1

lemma norm_mul (x y : L) : N (mul x y) = N x * N y := by
  simp [N, mul]
  ring

lemma star_mul (x : L) : mul (adj x) x = (N x,0,0,0) := by
  simp [mul, adj, N]
  repeat' first | apply And.intro | ring1

lemma coordinates (s t a b : ℤ) :
    discr (s,t,a,b) = 3*t^2+4*(a^2+a*b+b^2) := by
  simp [discr,N,tr]
  ring

lemma frame_discriminant (q r : L) :
    discr (mul (adj q) r) = 4*N q*N r - (tr (mul (adj q) r))^2 := by
  have h : N (adj q) = N q := by simp [N,adj]; ring
  unfold discr
  rw [norm_mul, h, mul_assoc]

lemma norm_frame (q r : L) (x y : ℤ) :
    N (scale x q + scale y r) =
      N q*x^2+tr (mul (adj q) r)*x*y+N r*y^2 := by
  simp [N, scale, tr, mul, adj]
  ring

lemma residue (s t a b : ℤ) :
    discr (s,t,a,b) - (a-b)^2 = 3*(t^2+(a+b)^2) := by
  rw [coordinates]
  ring

lemma transport (q r z : L) (a : ℤ) (ha : N q = a)
    (hr : mul q z = scale a r) (hp : a ≠ 0) : mul (adj q) r = z := by
  have h := congrArg (mul (adj q)) hr
  rw [← assoc, star_mul, ha] at h
  have hs (u v : L) : mul u (scale a v) = scale a (mul u v) := by
    simp [scale,mul]
    repeat' first | apply And.intro | ring1
  rw [hs] at h
  generalize mul (adj q) r = w at *
  simp [mul,scale,hp] at h
  exact Prod.ext (h.1.symm)
    (Prod.ext (h.2.1.symm)
      (Prod.ext (h.2.2.1.symm) (h.2.2.2.symm)))

lemma cayley (z : L) :
    mul z z + (N z,0,0,0) = scale (tr z) z := by
  simp [mul,N,tr,scale]
  repeat' first | apply And.intro | ring1

lemma trace_shift (z : L) (s : ℤ) :
    discr (z + (s,0,0,0)) = discr z := by
  simp [discr,N,tr]
  ring

lemma scalar_cancel (q : L) (a b : ℤ) (hp : N q ≠ 0)
    (h : mul q (a,0,0,0) = mul q (b,0,0,0)) : a = b := by
  have ht := congrArg (mul (adj q)) h
  rw [← assoc, ← assoc, star_mul] at ht
  simpa [mul,hp] using ht

lemma norm_division (x y k : L) :
    N (mul (adj y) x - scale (N y) k) = N y * N (x - mul y k) := by
  have ha : N (adj y) = N y := by simp [adj,N]; ring
  have ht := norm_mul (adj y) (x - mul y k)
  rw [ha] at ht
  rw [← ht]
  congr 1
  have hd (u v w : L) : mul u (v-w) = mul u v - mul u w := by
    simp [mul]
    repeat' first | apply And.intro | ring1
  rw [hd, ← assoc, star_mul]
  simp [mul,scale]

lemma norm_adj (q : L) : N (adj q) = N q := by
  simp [N,adj]
  ring

lemma reverse_frame (q r : L) :
    mul (mul r (adj q)) q = mul q (mul (adj q) r) ∧
    mul (mul r (adj q)) r = mul r (mul (adj q) r) ∧
    tr (mul r (adj q)) = tr (mul (adj q) r) ∧
    discr (mul r (adj q)) = discr (mul (adj q) r) := by
  have ht : tr (mul r (adj q)) = tr (mul (adj q) r) := by
    simp [tr,mul,adj]
    ring
  refine ⟨?_, assoc _ _ _, ht, ?_⟩
  · rw [assoc, ← assoc q, star_mul]
    have hs : mul q (adj q) = (N q,0,0,0) := by
      rw [← norm_adj q]
      have hh : adj (adj q) = q := by simp [adj]
      simpa only [hh] using star_mul (adj q)
    rw [hs]
    simp [mul,mul_comm]
  · unfold discr
    rw [ht, norm_mul, norm_mul, mul_comm (N r)]

lemma eisenstein_triangle (x y : ℝ) :
    (1-x-y)*(x^2+x*y+y^2) + x*((x-1)^2+(x-1)*y+y^2) +
      y*(x^2+x*(y-1)+(y-1)^2) ≤ 1/3 := by
  nlinarith only [sq_nonneg (3*x-1),sq_nonneg (3*y-1),sq_nonneg (3*x+3*y-2)]

end DiscreteGeometry.HexFrames
