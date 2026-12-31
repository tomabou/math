import NR53.TieLabDigitBoard

/-! The digit boundary supplies the prefix witness used by each stage. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Outer
open Finset Snapshot Phase Substitute.Pool Packing
open NR53.Interval
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {x : Launch.Task F} {c : Fin x.1.pairs → ℤ}
  {u N M k : ℕ} {δ P R C : ℝ}
open Ordinary Recovery.Extract Renew
open Phys.Uncut
variable {B : Board F} {d : Reader F}

variable (t : Phase.Trial F)
    (e : Guard.Kit F δ) (z : Solver F δ)

theorem initial_full :
    Branched.Full t.task.1.matrix
      (markedCost (weights t) (view t.task (board t)).marks) (view t.task (board t)).dual
      (view t.task (board t)).chosen (view t.task (board t)).live
      (board t).2.1 (board t).2.2.1 (board t).2.2.2 := by
  have w : (view t.task (board t)).marks = ∅ := unmarked _
  rw [w]
  erw [← t.work]
  exact (Rounds.initial t.starts).full

theorem initial_origin : Opened t.task (weights t) (view t.task (board t)) := by
  obtain ⟨b,p⟩ := (Rounds.initial t.starts).path
  rw [initial]
  exact ⟨_,_,b,Stamp.complete t.valid,p,
    Stamp.gap t.valid t.v (fun i => (Phase.next_gap t.j t.a i).2),rfl,t.initial_size.2⟩

end NR53.Branched.Rescan.Outer
