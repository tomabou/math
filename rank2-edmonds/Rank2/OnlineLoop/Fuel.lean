import Rank2.OnlineLoop.Contract
import Rank2.OnlineMeter.Potential
import Rank2.OnlineStart.Seed

/-! The initial loop bound is part of the data. We compute it from
the installed row headers, without looking through a logical memory. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
namespace Rank2.OnlineLoop
open Online Forest Forest.Epoch Forest.Epoch.Loop UniformForest UniformForest.Interior
open OnlinePhase
variable {d m n p c t q v w b k : ℕ} {f : Rates} {T : Assets f d m p} {j : Design m n p}

open Exterior UniformDense

def turns (a : BerthData m p) : Run ℕ :=
  let u := a.state.saved.grouped
  have h := a.state.saved.grouped_ok
  let l := Queue.Layout.make a.state u.val h.val a.opposed
  let x := OnlineMeter.potential l
  .step (x.val+1) (u.work+x.work+64)

theorem per_pos (m : ℕ) : m+1 ≤ per m :=
  Nat.le_mul_of_pos_right _ (pow_pos (span_pos m) _)

theorem per_pow (m : ℕ) {k : ℕ} (hk : k ≤ 7) : (m+1)*span m^k ≤ per m :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (span_pos m) hk)

theorem turns_ok (a : BerthData m p) :
    Post (turns a) (4096*per m) 0 (fun k => k = a.view.state.potential+1) := by
  have h := a.state.saved.grouped_ok
  let l := Queue.Layout.make a.state _ h.val a.opposed
  have u := OnlineMeter.potential_ok l
  refine ⟨congrArg (·+1) u.val,?_,le_rfl⟩
  change a.state.saved.grouped.work+(OnlineMeter.potential l).work+64 ≤ _
  have hs := h.work.trans ((Nat.le_add_right _ _).trans (Saved.group_budget m))
  have hx : (OnlineMeter.potential l).work ≤ 2000 * per m :=
    u.work.trans (by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (by simpa [OnlinePhase.span] using per_pow m (k:=1) (by decide)))
  have hp := per_pos m
  omega

theorem turns_le (a : BerthData m p) :
    (turns a).val ≤ 8*((m+1)*span m) := by
  rw [(turns_ok a).val]
  have h := a.view.state.potential_le
  have hu : m * Nat.log 2 m ≤ (m+1) * span m := Nat.mul_le_mul (by omega)
    ((Nat.log_mono_right (show m ≤ m+1 by omega)).trans (Nat.le_add_right _ _))
  have hv := Nat.le_mul_of_pos_right (m+1) (span_pos m)
  omega

end Rank2.OnlineLoop
