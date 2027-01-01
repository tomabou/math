import FastLDMI.Blocking.Pipe.Tier.PrimeFrame

/-! Each probe pays the cursor reset from the board. The number of masks is computed once. Replay pays another reset when sealing the result. -/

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
def prefixSearch (axis : Axis I) (interval : ℕ) (ms : List (Finset I))
    (board : BidBoard I X K D) (p : Hardware.Backend I K D)
    (storage limit : ℕ) (xs : List (Bid D I K)) :=
  let n := lengthRun ms
  let fuel := Flow.reserve storage n.value interval limit
  let z := Hardware.decision (probeBoard axis n.value interval board p limit fuel xs) xs
  (MM.Result.mk z.1.value (indexBudgetTime+n.cost+z.1.cost+4*arith1),z.2)

def Replay (board : BidBoard I X K D) (xs : List (Bid D I K))
    (u : Result (Decision I D × Inbox I K)) (z : Artifact D I X K) :=
  let x := copyBefore u.value.1.position xs
  ∃ y, board.Read u.value.2 x.value u.value.1.answer y ∧
    z = ⟨(u.value.1,y.value),u.cost+x.cost+board.initial.cost+y.cost+receiptCost⟩

def Run (axis : Axis I) (interval : ℕ) (ms : List (Finset I))
    (board : BidBoard I X K D) (p : Hardware.Backend I K D)
    (storage limit : ℕ) (xs : List (Bid D I K))
    (z : Artifact D I X K) (r : Result (List p.port.Table)) :=
  let v := prefixSearch axis interval ms board p storage limit xs
  Replay board xs v.1 z ∧ r = v.2

theorem prefixSearch_eq (A : I → I → K) (μ : List X) (g : Pilot w rq hs)
    (p : Hardware.Backend I K D) (storage limit : ℕ) (xs : List (Bid D I K)) :
    prefixSearch w.dia rq.interval hs (fullBoard A μ g D) p storage limit xs =
      choosePrefix A μ g p storage limit xs := by
  simp only [prefixSearch,choosePrefix,length_value,board_probe]

theorem run_iff (A : I → I → K) (μ : List X) (g : Pilot w rq hs)
    (p : Hardware.Backend I K D) (storage limit : ℕ) (xs : List (Bid D I K))
    (z : Artifact D I X K) (r : Result (List p.port.Table)) :
    Run w.dia rq.interval hs (fullBoard A μ g D) p storage limit xs z r ↔
      Hardware.Session A μ g p storage limit xs z r := by
  simp only [Run,prefixSearch_eq,Hardware.Session,Hardware.Finish,recall_board,sealResult,Replay]
  rfl

end Supplied

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

