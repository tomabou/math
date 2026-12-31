import NR53.MassSchedule

/-! The counter is advanced once per stream element, including all local operations. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Held.Online.Flex.Mass
open Finset NR53.Held.Online.Sweep
open Windows.Pending (span)
variable {F X : Type} [Field F] [DecidableEq F]
  {n m k i j h r s t w l : ℕ} {B A : Grid F}
  {b o : Bool} {z y : Frame F} {v : F} {q : Command F}
  {p u : Mem ℕ} {g : Mem Bool}
open Classical
variable {o₁ o₂ : Mem Bool} {S T : Finset ℕ}
variable {v' p' : Mem ℕ} {Q S' : Tape F} {q' : Command F} {a d f : ℕ}
open Windows.Pending (Action Hierarchy Schedule Legal Room stamps clock bulk mode fst snd adds unit common_schedule)
open Alarm.Pilot (fetch message tape_time)
open Windows.Pending (charge work one_scale coarse total last_le)
variable {δ : ℝ}

theorem fixed_retag {k : X → ℕ} {q : X → Command F}
    (a : Fixed F k) (b : Fixed F q) :
    Fixed F (fun x => retag (k x) (q x)) := by
  have g := b.fst.fst.fst
  have w : Fixed F (fun x => min (time (q x)) (k x)) :=
    ((g.lt a).by_test g a).congr fun x => by unfold time;split <;> omega
  exact ((w.pair b.fst.fst.snd).pair b.fst.snd).pair b.snd

theorem fixed_afterCount {k : X → ℕ} {q : X → Command F}
    (a : Fixed F k) (b : Fixed F q) :
    Fixed F (fun x => afterCount (k x) (q x)) :=
  a.inc ((b.fst.fst.snd.eq (.num 0)).by_test (.num 1) (.num 0))

end NR53.Held.Online.Flex.Mass
