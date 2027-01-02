import NR15.Shear.Short
set_option autoImplicit false
noncomputable section
namespace NR15.Spur
open NR53 Finset
variable {a b n u k c N H Q r p w : ℕ} {δ : ℝ}


def ticket (N H b k u p : ℕ) :=
  64*(N*(k+1+H*p) + u*(H+logFactor N+b+1))

def sheet (N H Q : ℕ) :=
  10000*N*(H*H+H*Q)*(logFactor N+1)

def amount (N H Q : ℕ) :=
  100000*N*(H*H+H*Q)*(logFactor N+1)^2

def adjust (δ : ℝ) (H x : ℕ) := ((H*H:ℕ):ℝ)^δ * x
def price (δ : ℝ) (N H Q : ℕ) := adjust δ H (amount N H Q)

theorem grow (d : 0 ≤ δ) (h : 0 < H) (x : ℕ) : (x:ℝ) ≤ adjust δ H x :=
  le_mul_of_one_le_left (by positivity)
    (Real.one_le_rpow (Nat.one_le_cast.mpr (Nat.mul_pos h h)) d)

theorem adjust_mono (e : a ≤ b) (δ : ℝ) (H : ℕ) : adjust δ H a ≤ adjust δ H b :=
  mul_le_mul_of_nonneg_left (Nat.cast_le.mpr e) (by positivity)

theorem logarithm (n : ℕ) : logFactor n ≤ n+1 :=
  Nat.le_of_lt_succ (Nat.log_lt_self _ (by omega))

theorem cheap (i : 0 < N) (s : u ≤ N) (r : b ≤ N)
    (y : k ≤ N) (z : k ≤ H) (δ : ℝ) (p : ℕ) :
    Shear.shortPrice δ u b k H N 4 p ≤ adjust δ H (ticket N H b k u p) := by
  apply adjust_mono
  have l := logFactor_mono s
  have v := logarithm N
  let f := k+logFactor u+2+b*(4+5)
  have x : f ≤ 16*N := by unfold f;omega
  have m : f ≤ 9*(H+logFactor N+b+1) := by unfold f;omega
  have w := Nat.mul_le_mul_left (k+2) x
  have t := Nat.mul_le_mul_left u m
  change 2*((u+k+2)*f+N*H*p) ≤ 64*(N*(k+1+H*p) + u*(H+logFactor N+b+1))
  nlinarith only [w,t,Nat.zero_le (u*(H+logFactor N+b+1)),Nat.zero_le (N*k),
    Nat.zero_le (N*H*p)]

theorem stamp_le (i : 0 < N) (s : a ≤ N) (H b k u p : ℕ) :
    (a+1)*(k+1) ≤ ticket N H b k u p := by
  have y : a+1 ≤ 64*N := by omega
  refine (Nat.mul_le_mul y (show k+1 ≤ k+1+H*p by omega)).trans ?_
  rw [ticket,Nat.mul_add 64 (N*_)]
  exact (Nat.mul_assoc _ _ _).le.trans (Nat.le_add_right _ _)

theorem total_le (h : 0 < H) (a₀ : a ≤ N) (b₀ : b ≤ N)
    (r₀ : a*b ≤ N*(H*H)) (e : k ≤ H*H) (l : c ≤ H*H) (l₁ : c ≤ N)
    (x : u ≤ a+c) (d : p ≤ Q) :
    64*(N*(k+c+H*p)+u*(H+logFactor N+b+1)) ≤ sheet N H Q := by
  have w₁ : k+c+H*p ≤ 2*(H*H+H*Q) := by
    have := Nat.mul_le_mul_left H d
    omega
  have q₀ : H+logFactor N+b+1 ≤ 4*(H*H)*(logFactor N+1)+b := by
    have := Nat.le_mul_of_pos_left (logFactor N+1) (Nat.mul_pos h h)
    have t := Nat.le_mul_of_pos_right (H*H) (show 0 < logFactor N + 1 by omega)
    have z := Nat.le_mul_of_pos_left H h
    rw [Nat.mul_assoc 4]
    omega
  have v₃ : c*b ≤ H*H*N := Nat.mul_le_mul l b₀
  have q₁ := Nat.mul_le_mul_left u q₀
  have q₂ := Nat.mul_le_mul_right b x
  have q₃ : u ≤ 2*N := by omega
  have q₄ := Nat.mul_le_mul_right (4*(H*H)*(logFactor N+1)) q₃
  have q₅ := Nat.mul_le_mul_left N w₁
  unfold sheet
  nlinarith only [q₁,q₂,q₄,q₅,r₀,v₃,Nat.zero_le (N*H*H),Nat.zero_le (N*H*Q),
    Nat.zero_le (N*H*H*logFactor N),Nat.zero_le (N*H*Q*logFactor N)]

end NR15.Spur

