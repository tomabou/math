import Rank2.OnlineLocal.Schedule
import Rank2.OnlineLocal.Extract

/-! Read out an actual move on the support returned by the pass,
or return the zero displacement if every comparison succeeded. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal.Exit
open Online Local Local.Verify Session
variable {d n p m q c b : ℕ}

def endAt (e : Exit.Worker d q c b) (p : ℕ) (z : Result n m) :
    FF (conclude e.read.routine.spec e.kit.spec p (result z))
      (Exit.fee m q c) (price m+2*b+192) := by
  have h : 64 ≤ Exit.fee m q c := by unfold Exit.fee;omega
  exact FF'.option (p:=fun x : Result n m => conclude e.read.routine.spec e.kit.spec p
    (result x)) z
    (fun _ => (FF'.fixed ((noAt d n p m).mono h le_rfl)).pad (by omega))
    (fun x => (FF'.after ((rowAt d p x.1 m).mono h le_rfl)
      (extractAt e x.2 p)).pad (by omega))

end Rank2.OnlineLocal.Exit
