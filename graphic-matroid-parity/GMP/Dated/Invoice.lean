import GMP.Dated.Machine
import GMP.Panels.Schedule.Budget
import GMP.Press.Calendar

/-!
# Cost of one preparation at any date up to the cap
-/

namespace GMP.Dated

open GMP.Panels GMP.Queries
open GMP.Tour.History (Data)

variable {W : Type}

def charge (F : Thick.Device W Data) (n k cap C e D : ℕ) :=
  F.cost n * Thick.radix n * (cap*(k+1)+1) +
    C*(Time.width n+1)^e * Thick.radix n * (cap*Press.wall k cap true+1) +
      D*(k+1)*(cap+1)^3*(1+10*Time.width n) + 1000

theorem bound {n m k t cap p q z : ℕ} (F : Thick.Device W Data) (C e D : ℕ)
    (sh : Budget.Shape n m k) (sm : t ≤ cap)
    (atlas : p ≤ D*(k+1)*(t+1)^3*(Time.width (Tree.capacity n m)+1))
    (refresh : q ≤ F.cost n * Thick.radix n * (t*(k+1)+1))
    (quick : z ≤ C*(Time.width n+1)^e * Thick.radix n * (t*Press.wall k cap true+1)) :
    p+(q+z+1)+1 ≤ charge F n k cap C e D := by
  have a : p ≤ D*(k+1)*(cap+1)^3*(1+10*Time.width n) :=
    atlas.trans (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ sm) _))
      (by have := sh.depth; omega))
  have b := refresh.trans (Nat.mul_le_mul_left _
    (Nat.succ_le_succ (Nat.mul_le_mul_right _ sm)))
  have c := quick.trans (Nat.mul_le_mul_left _
    (Nat.succ_le_succ (Nat.mul_le_mul_right _ sm)))
  simp only [Nat.succ_eq_add_one] at b c
  unfold charge
  omega

end GMP.Dated
