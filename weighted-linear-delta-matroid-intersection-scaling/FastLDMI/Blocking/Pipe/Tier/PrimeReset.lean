import FastLDMI.Blocking.Pipe.Tier.PrimeWake

/-! A trial resets the two outer layers and all slab cursors. The same reset and clock are used for the final replay. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
noncomputable section
open Flow
variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    [Fintype I] [Fintype X] {A : I → I → K} {d : Arms.Dag.Order X}
    {w : Zone I X K} {rq : Room w.plan.slot} {q : Room d}
    {C E : Finset I} {D : Type}
namespace Supplied

open Station Hardware
variable {L H T : Finset I} {hs : List (Finset I)} {μ : List X}
    {s : Domain I}
variable {cap : ℕ} {ln : Memo.Link X I K}

variable {c : Seed I X K} {ss : List (Seed I X K)}
set_option synthInstance.maxSize 2200
def resetRows (A : I → I → K) (g : Pilot w rq hs) (D : Type)
    (ms : List (Finset I)) (ss : List (Seed I X K)) :
    Option (Result (wheels A g D).State) :=
  (wakeRows w A D g.body w.live ms ss).map fun t =>
    ⟨(none,(0,none),t.value),callWith 3+t.cost+localOps 6 1 10⟩

theorem resetRows_eq (A : I → I → K) (μ : List X) (g : Pilot w rq hs) (D : Type) :
    resetRows A g D hs (expectedLine (use w 0) μ w.live hs) =
      some (warmup A μ g D) := by
  rw [resetRows,wakeRows_eq]
  rfl

theorem Complete.lengths (h : Complete w rq μ L hs ss) : ss.length = hs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.length_cons,ih]

/-- The stage tag already distinguishes a slab from the terminal.
For the two synchronized lists we need only the head and tail pointers.
The fifth read supplies the next live set. -/
theorem cursor_parts :
    localOps 8 1 20 = test1 + 2 * fields 2 + fetch1 + fields 3 + formNode 20 + produce 1 := by
  decide

end Supplied

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

