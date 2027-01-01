import FastLDMI.Blocking.Pipe.Tier.LiteBoardAll

/-! The prefix probe factors through the closed board. Its answer, requests, cache and both metered results are unchanged after removing the hidden data. -/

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
namespace Hardware

open Station
variable {L H T : Finset I} {hs : List (Finset I)} {μ : List X}
    {s : Domain I}
variable {cap : ℕ} {ln : Memo.Link X I K}
variable {g : Pilot w rq hs} {p p₀ p₁ : Backend I K D}
   {i j n limit budget storage : ℕ} {xs : List (Bid D I K)}

def probeBoard (axis : Axis I) (depth interval : ℕ)
    (board : Board I K D (Bid D I K) (Compact I X K)) (p : Backend I K D)
    (limit budget : ℕ) (xs : List (Bid D I K)) : Probe I K D p.port.Table := fun i =>
  let t := invoke (freshCache K axis) ()
  let u := copyBefore i xs
  let q := board.initial
  let clear := axis.len*(test1+fetch1+store1+pass1)
  let f := guard limit (7*depth+3) budget
  let v := run p.port interval limit f board.hardware q.value u.value t.value p.seed.value (fun _ => none)
  let phase := preparation+t.cost+u.cost+v.1.cost
  let fresh := clear+callWith 2+q.cost+callWith 5+v.2.2.cost+localOps 12 2 9
  (⟨⟨v.1.value.answer,v.1.value.cache,v.1.value.ledger,v.2.2.value⟩,
    phase+fresh⟩,p.pack v.2.1)

theorem board_probe (A : I → I → K) (μ : List X) (g : Pilot w rq hs) (p : Backend I K D)
    (limit budget : ℕ) (xs : List (Bid D I K)) :
    probeBoard w.dia hs.length rq.interval (fullBoard A μ g D) p limit budget xs =
      probe A μ g p limit budget xs := by
  funext i
  dsimp only [probeBoard,fullBoard,Board.ofRig]
  rw [plain_run]
  rfl

theorem scrub_probe (A : I → I → K) (μ : List X) (g : Pilot w rq hs) (p : Backend I K D)
    (limit budget : ℕ) (xs : List (Bid D I K)) :
    probe A μ (scrubPilot g) p limit budget xs = probe A μ g p limit budget xs := by
  rw [←board_probe,←board_probe,scrub_full]
  rfl

theorem scrub_choice (A : I → I → K) (μ : List X) (g : Pilot w rq hs) (p : Backend I K D)
    (storage limit : ℕ) (xs : List (Bid D I K)) :
    choosePrefix A μ (scrubPilot g) p storage limit xs = choosePrefix A μ g p storage limit xs := by
  simp only [choosePrefix,scrub_probe]


end Hardware

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

