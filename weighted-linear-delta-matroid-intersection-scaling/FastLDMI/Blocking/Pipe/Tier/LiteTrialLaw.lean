import FastLDMI.Blocking.Pipe.Tier.LiteTrialRun

/-! A probe contract records the value and ledger, the actual cache image, and both front and service charges. -/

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

def expected (μ : List X) (g : Pilot w rq hs) (limit budget : ℕ)
    (xs : List (Bid D I K)) (i : ℕ) :=
  Flow.restart w.dia (w₀:=engine μ g D) rq.interval (compiled μ g D) limit budget xs i

structure TrialLaw (μ : List X) (g : Pilot w rq hs) (p : Backend I K D)
    (limit budget : ℕ) (xs : List (Bid D I K))
    (r : Probe I K D p.port.Table) : Prop where
  results : ∀ i,
    let x := expected μ g limit budget xs i
    let v := r i
    let a := startTrial μ g x.value.ledger
    v.1.value = ⟨x.value.answer,x.value.cache,x.value.ledger,a.value⟩ ∧
    v.2 = p.invoice x.value.ledger ∧
    v.1.cost ≤ 128*(x.cost+a.cost)

structure Suitable (A : I → I → K) (μ : List X) (g : Pilot w rq hs) : Prop where
  common : Hardware.common g.base.area g.body
  diag : ∀ H ∈ hs, block H A = block H w.matrix
  order : StrictAnti w.plan.ord
  phases : ∃ cap ln, Cascade w.matrix w.sources w.plan μ w.ports cap w.live hs ln

theorem probe_same (e : p₀.port.Same p₁.port) (A : I → I → K) (μ : List X)
    (g : Pilot w rq hs) (limit budget : ℕ) (xs : List (Bid D I K)) (i : ℕ) :
    (probe A μ g p₀ limit budget xs i).1 = (probe A μ g p₁ limit budget xs i).1 := by
  obtain ⟨a,b⟩ := run_same e rq.interval limit (guard limit (7*hs.length+3) budget)
    (wheels A g D) (warmup A μ g D).value (copyBefore i xs).value
    (invoke (freshCache K w.dia) ()).value p₀.seed.value p₁.seed.value (fun _ => none)
  simp only [probe,a,b]


end Hardware

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

