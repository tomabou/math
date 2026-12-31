import Rank2.Synth.Build
import Rank2.Static.Emit

set_option autoImplicit false
namespace Rank2.Synth
open Rank2.Normal

theorem build_longest {n p m w b : ℕ} {full : Bool} (hs : Succeeds n p m full w b) :
    (build hs).longest ≤ budget w m := by
  unfold build
  split
  · let r : Audit.Report n p m := (0,fun _ => false)
    exact (finish_longest (A := Data n p m) r).le.trans (Nat.le_add_left ..)
  · exact (deliver_longest _).trans (budget_mono (selected hs).1)

end Rank2.Synth
