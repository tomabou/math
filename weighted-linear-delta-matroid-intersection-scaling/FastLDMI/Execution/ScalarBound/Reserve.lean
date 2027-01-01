import FastLDMI.Execution.ScalarBound.Driver
import FastLDMI.Numeric.Transfer

/-! # The multiplication of the public size and the final mask extraction -/

namespace FastLDMI.Scaling.ScalarBound
open DigitSteps Driver Driver.Shield

variable {A B C X S : Type} {m n W b : Nat}
set_option maxHeartbeats 210000

open Reduction.Physical
variable {k : Nat} {P : Routines X (Answer m S) m} {c : Fin m → Int}

theorem reserve_range (x : X) (c : Fin m → Int)
    (hn : 0 < n) (hk : 0 < k) (le : k ≤ 256) :
    Safe m (limit (k*n) W) (reserve k le) (x,n,c) := by
  have t := dimension (W:=W) (Nat.mul_pos hk hn)
  have z := Nat.le_mul_of_pos_left n hk
  have y := Nat.le_mul_of_pos_right k hn
  unfold reserve
  refine Safe.src.l.pair ((Safe.num.mul Safe.src.r.l ?_).pair Safe.src.r.r)
  simp only [id,binary,small,limit,← Int.natCast_mul,Int.natAbs_natCast]
  omega

theorem optimizer_range (x : X) (hn : 0 < n) (hc : ∀ i, (c i).natAbs ≤ sourceBound n W) :
    Secure (limit n W) (optimizer P) (x,n,c) := by
  unfold optimizer
  refine Secure.seq (program_range x hn hc) ?_
  intro _ _ _
  exact Secure.code Safe.left

theorem reserve_program (x : X) (hn : 0 < n) (hk : 0 < k) (le : k ≤ 256)
    (hc : ∀ i, (c i).natAbs ≤ sourceBound n W) :
    Secure (limit (k*n) W) (.seq (.localOp (reserve k le)) (optimizer P)) (x,n,c) := by
  refine Secure.local_seq (reserve_range x c hn hk le) ?_
  rw [← Int.natCast_mul]
  apply optimizer_range x (Nat.mul_pos hk hn)
  intro i
  exact (hc i).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ hk)) _)

end FastLDMI.Scaling.ScalarBound

