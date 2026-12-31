import NR53.SweepTape
import NR53.PilotTape

/-! A mathematical tape and its layout are exactly the values and directions seen by the previously costed online interpreter on that tape. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Held.Online.Sweep
open Finset Windows.Pending
variable {F X : Type} [Field F] [DecidableEq F]
  {n m k p i j h r s t w c l : ℕ} {B A : Grid F}
  {b o : Bool} {z y : Frame F} {d e : Offset F} {v : F} {q : Command F}

open Alarm.Pilot
variable {x : Alarm.Pilot.Tape F}

theorem fetch_values (i : ℕ) :
    (whole (fetch F) x i).2 = values x.2.1 x.2.2 i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change explicit (whole (fetch F) x i).2 (request (fetch F) x i) = _
    rw [message,ih]
    rfl

theorem fetch_frames (i : ℕ) :
    layout (fetch F) x i = frames x.2.1 (init x.1.1.1 x.1.1.2 x.2.2) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change update (layout (fetch F) x i) (request (fetch F) x i) = _
    rw [message,ih]
    rfl

theorem fetch_actions :
    actions (fetch F) x = fun i => marker (x.2.1 i) := by
  funext i
  rw [actions,message]

end NR53.Held.Online.Sweep
