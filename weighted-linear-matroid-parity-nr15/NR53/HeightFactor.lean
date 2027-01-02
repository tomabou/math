import NR53.HeightCycle
import NR53.RoundsBox

/-! The bisection cost is logarithmic in the dimension, including arbitrarily many equal-support unary frames. No time horizon or digit value enters this bound. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rounds
open Finset Phase Forest Launch Substitute.Pool Packing
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {x : Launch.Task F} {c : Fin x.1.pairs → ℤ}
  {k : ℕ} {δ : ℝ} {d : Reader F}
open Restart
variable {j q N : ℕ} {s : State F}
open Phys.Bands
variable {z : Depot F} {t : Trial F}

theorem depth_total (a : Restart.Short z q) :
    Front.heightSum (Branched.start z 0) ≤ z.1.1.1.1.1*q := by
  let n := z.1.1.1.1.1
  have l (i : Fin n) (_ : i ∈ univ) : (z.2 i.val).2.1 ≤ q := a _ i.isLt
  simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    using! (sum_le_sum l)

theorem depth_log (a : Restart.Short z (j * increment q))
    (u : z.1.1.1.1.1 ≤ N) (b : j ≤ N) (l : q ≤ N) :
    logFactor (Front.heightSum (Branched.start z 0)+1) ≤ 8*logFactor N := by
  have h := (depth_total a).trans (Nat.mul_le_mul u (Nat.mul_le_mul b (inc_le l)))
  have w : N*(N*increment N)+1+2 ≤ (N+2)^4 := by
    unfold increment
    linarith [Nat.zero_le (N^3), Nat.zero_le (N^2), Nat.zero_le N]
  have p : N+2 < 2^(logFactor N+1) := Nat.lt_pow_succ_log_self (by decide) _
  have t := Nat.pow_lt_pow_left p (by decide : (4:ℕ) ≠ 0)
  rw [← pow_mul] at t
  have m : logFactor (Front.heightSum (Branched.start z 0)+1) < (logFactor N+1)*4 :=
    Nat.log_lt_of_lt_pow (by omega) ((Nat.add_le_add_right (Nat.add_le_add_right h 1) 2).trans_lt
      (w.trans_lt t))
  have := logFactor_pos N
  omega

end NR53.Branched.Rounds
