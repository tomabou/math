import GMP.Press.Calendar

/-! # Prepay the per-level physical preparation -/

namespace GMP.Press

open GMP.Cost GMP.Panels GMP.Queries

variable {n k cap day i j q a b c d : ℕ} {ε : Bool}


variable {fees old after cost : ℕ}

/-- The height-dependent work has been reserved at setup. Releasing
one coupon pays for issuing both sides of one more rectangle. -/
def balance (k fees old after i : ℕ) :=
  if i ≤ k then old-i*fees else after

theorem pay_start (k fees old after : ℕ) : balance k fees old after 0 = old := by
  simp [balance]

theorem pay_end (k fees old after : ℕ) : balance k fees old after (k+1) = after := by
  simp [balance]

theorem pay_wait (lt : i < k) (full : (k+1)*fees ≤ old)
    (small : cost ≤ fees+100) :
    cost+2 + balance k fees old after (i+1) ≤ 102 + balance k fees old after i := by
  have b := (Nat.mul_le_mul_right fees (show i+1 ≤ k+1 by omega)).trans full
  rw [balance,balance,ite_eq_left (show i+1 ≤ k from lt),ite_eq_left lt.le,
    Nat.succ_mul]
  rw [Nat.succ_mul] at b
  omega

theorem pay_done {v u work ship flow : ℕ}
    (price : cost ≤ fees+ship) (fee : work+v ≤ flow+u)
    (save : old = a + (k+1)*fees + u) (new : after = a+v) :
    cost+(work+1)+1 + balance k fees old after (k+1) ≤
      ship+flow+2 + balance k fees old after k := by
  rw [pay_end,balance,ite_eq_left le_rfl]
  rw [Nat.succ_mul] at save
  omega

end GMP.Press
