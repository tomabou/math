import Mathlib.Tactic.Ring

/-! Integer monomial upper bounds. The scale is fixed across all
calls, so ceilings for the input size are paid just once. -/
set_option autoImplicit false
namespace Rank2.Large

def Mono (q x a i : ℕ) := x ≤ a * q^i

namespace Mono
variable {q x y a b i j : ℕ}

theorem const (q a : ℕ) : Mono q a a 0 := by simp [Mono]
theorem power (q i : ℕ) : Mono q (q^i) 1 i := by simp [Mono]
theorem one (h : x ≤ q^i) : Mono q x 1 i := by simpa [Mono] using h
theorem from_le (hx : Mono q x a i) (h : y ≤ x) : Mono q y a i := h.trans hx
theorem widen (hx : Mono q x a i) (hq : 1 ≤ q) (hi : i ≤ j) : Mono q x a j :=
  le_trans hx (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hq hi))

theorem add (hx : Mono q x a i) (hy : Mono q y b i) : Mono q (x+y) (a+b) i := by
  unfold Mono
  rw [Nat.add_mul]; exact Nat.add_le_add hx hy

theorem sum (hx : Mono q x a i) (hy : Mono q y b j) (hq : 1 ≤ q) :
    Mono q (x+y) (a+b) (max i j) :=
  (hx.widen hq (le_max_left ..)).add (hy.widen hq (le_max_right ..))

theorem mul (hx : Mono q x a i) (hy : Mono q y b j) : Mono q (x*y) (a*b) (i+j) := by
  unfold Mono
  exact (Nat.mul_le_mul hx hy).trans (by rw [pow_add]; ring_nf; exact le_rfl)

theorem scale (hx : Mono q x a i) (n : ℕ) : Mono q (n*x) (n*a) i := by
  unfold Mono
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ hx

theorem times (hx : Mono q x a i) (n : ℕ) : Mono q (x*n) (n*a) i :=
  Nat.mul_comm n x ▸ hx.scale n

theorem shift (hx : Mono q x a i) (ha : a ≤ q) : x ≤ q^(i+1) := by
  rw [pow_succ']
  exact le_trans hx (Nat.mul_le_mul_right _ ha)

theorem quot (hx : Mono q x a (i+j)) (hq : 1 ≤ q) :
    Mono q (x/q^j) a i := by
  have hs : 0 < q^j := pow_pos hq _
  apply Nat.le_of_mul_le_mul_right _ hs
  exact (Nat.div_mul_le_self ..).trans (le_trans hx (by rw [pow_add,Nat.mul_assoc]))

end Mono

end Rank2.Large
