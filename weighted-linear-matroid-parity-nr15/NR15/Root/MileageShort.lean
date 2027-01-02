import NR15.Root.MileageFull

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Mileage
open NR53 Real Finset NR15.Root.Vault
open NR15.Root.Board.Phase
variable {R N G m q W a b t k i j w y d u r : ℕ} {ε z p : ℝ}

theorem sqrt_nat (n : ℕ) : √(n:ℝ) ≤ n := by
  rw [sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  exact_mod_cast (Nat.le_self_pow (by decide : 2 ≠ 0) n)

theorem sqrt_quarter (R : ℕ) : √(√(R:ℝ)) ≤ √(R:ℝ) := sqrt_le_sqrt (sqrt_nat R)

theorem square_root (u : q^2 ≤ R) : (q:ℝ) ≤ √(R:ℝ) :=
  (le_sqrt (by positivity) (by positivity)).mpr (by exact_mod_cast u)

theorem short_limit (p : G^8 < R) (z : q^6 ≤ R^3*G^8) (h : 0 < G) :
    G^2*q ≤ R := by
  apply (Nat.pow_le_pow_iff_left (by decide : 6 ≠ 0)).mp
  calc
    _ = G^12*q^6 := by ring
    _ ≤ G^12 * (R^3*G^8) := Nat.mul_le_mul_left _ z
    _ = G^20 * R^3 := by ring
    _ ≤ G^24 * R^3 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right h (by decide))
    _ = (G^8)^3*R^3 := by ring
    _ ≤ R^3*R^3 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left p.le _)
    _ = R^6 := by ring

theorem sqrt_short (u : G^2*q ≤ R) (w : q ≤ m) :
    (G:ℝ)*q*√(m:ℝ) ≤ √(R:ℝ)*m := by
  have z : (G:ℝ)^2*q ≤ R := by exact_mod_cast u
  have b : (q:ℝ) ≤ m := by exact_mod_cast w
  have c := mul_le_mul z b (by positivity) (by positivity)
  have d := mul_le_mul_of_nonneg_right c (Nat.cast_nonneg (α:=ℝ) m)
  have t : ((G:ℝ)*q*√(m:ℝ))^2 ≤ (√(R:ℝ)*m)^2 := by
    rw [mul_pow,mul_pow,mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)]
    linarith only [d]
  exact le_of_sq_le_sq t (by positivity)

namespace Scale
variable (s : Scale N R G ε)
include s

theorem effort_short (p : G^8 < R) (z : q^6 ≤ R^3*G^8) (w : q ≤ m) :
    (G:ℝ)*effort R m q ≤ 3*√(R:ℝ)*m := by
  have d := sqrt_short (short_limit p z s.rounds) w
  have h : G^4 ≤ R := (Nat.pow_le_pow_right s.rounds (by decide : 4 ≤ 8)).trans p.le
  have y : (G:ℝ) ≤ √(√(R:ℝ)) := by
    have t := square_root (show (G^2)^2 ≤ R by rw [←pow_mul]; exact h)
    rw [Nat.cast_pow] at t
    exact (le_sqrt (by positivity) (by positivity)).mpr t
  have a := mul_le_mul_of_nonneg_right y (sqrt_nonneg (√(R:ℝ)))
  rw [mul_self_sqrt (by positivity)] at a
  have u := mul_le_mul_of_nonneg_right a (Nat.cast_nonneg (α:=ℝ) m)
  have v := mul_le_mul_of_nonneg_right (y.trans (sqrt_quarter R))
    (Nat.cast_nonneg (α:=ℝ) m)
  unfold effort draw
  linarith only [u,v,d]

theorem effort_late (p : q^2 ≤ R) (m : ℕ) :
    effort R m q ≤ 3*√(R:ℝ)*m := by
  have y := mul_le_mul (square_root p) (sqrt_nat m) (by positivity) (by positivity)
  have u := mul_le_mul_of_nonneg_right (sqrt_quarter R) (Nat.cast_nonneg (α:=ℝ) m)
  have v : (m:ℝ) ≤ √(R:ℝ)*m := le_mul_of_one_le_left (by positivity) s.rs
  unfold effort draw
  linarith only [y,u,v]

end Scale

end NR15.Root.Mileage
