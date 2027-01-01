import FastLDMI.Blocking.Pipe.Tier.LiteTrialLaw

/-! Verified actual probes. The old checkpoint analysis controls the physical charge by telescoping state balances, even at a fuel cutoff. -/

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

theorem trial_law (h : Suitable A μ g)
    (v : p.Valid g.base w.plan.row w.matrix) (limit budget : ℕ) (xs : List (Bid D I K)) :
    TrialLaw μ g p limit budget xs (probe A μ g p limit budget xs) := by
  obtain ⟨n,ln,k⟩ := h.phases
  constructor
  intro i
  have a := run_ok (together A μ D g h.common h.diag) v.supplies limit
    (guard limit (7*hs.length+3) budget)
    (inbox:=fun _ => none) (by simp [Loaded])
    (warmup_ready D g h.common h.diag h.order k)
    ((Cable.bare_iff _).mpr (Eq.refl (copyBefore i xs).value)) p.seed.value
  have charge := a.time
  rw [warmup_zero,Nat.add_zero] at charge
  simp only [probe,expected,Flow.restart,invoke_value,Station.clock,startTrial,
    warmup_cost]
  rw [←a.answer,←a.cache,←a.ledger,a.supply,v.estimate]
  refine ⟨rfl, rfl, ?_⟩
  omega


end Hardware

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

