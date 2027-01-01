import FastLDMI.Blocking.Pipe.Tier.LiteTrialChain

/-! Switching the numeric service implementation preserves the entire front result and its actual metered duration. -/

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

theorem bisection_same {Y Z : Type} {r : Probe I K D Y} {v : Probe I K D Z}
    (h : ∀ i, (r i).1 = (v i).1) (n i j : ℕ) :
    (bisection r n i j).1 = (bisection v n i j).1 := by
  induction n generalizing i j with
  | zero => rfl
  | succ n ih =>
    rw [bisection,bisection]
    split
    · dsimp only
      rw [h,ih]
    rfl

theorem decision_same {Y Z : Type} {r : Probe I K D Y} {v : Probe I K D Z}
    (h : ∀ i, (r i).1 = (v i).1) (xs : List (Bid D I K)) :
    (decision r xs).1 = (decision v xs).1 := by
  simp only [decision,h,bisection_same h]

theorem choosePrefix_same (e : p₀.port.Same p₁.port) (A : I → I → K) (μ : List X)
    (g : Pilot w rq hs) (storage limit : ℕ) (xs : List (Bid D I K)) :
    (choosePrefix A μ g p₀ storage limit xs).1 = (choosePrefix A μ g p₁ storage limit xs).1 := by
  simp only [choosePrefix,decision_same (probe_same e A μ g _ _ xs)]


end Hardware

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

