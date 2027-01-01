import FastLDMI.Blocking.Pipe.Tier.LiteBisectionLaw

/-! Retention and exact accounting of the mandatory final prefix trial. -/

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

variable {r : Probe I K D p.port.Table}

structure Paid (μ : List X) (g : Pilot w rq hs) (p : Backend I K D)
    (x : Result (Decision I D))
    (z : Result (Decision I D × Inbox I K) × Result (List p.port.Table)) : Prop where
  value : z.1.value = (x.value,(account μ g x.value.record).value)
  rounds : z.2 = Numeric.walk p.invoice x.value.record
  cost : z.1.cost ≤ 128*(x.cost+(account μ g x.value.record).cost)

theorem decide_ok (e : TrialLaw μ g p limit budget xs r) :
    Paid μ g p
      (Flow.decidePrefix w.dia (w₀:=engine μ g D) rq.interval (compiled μ g D)
        limit budget xs) (decision r xs) := by
  let n := (lengthRun xs).value + 1
  let b := idealLocate μ g limit budget xs n 0 n
  obtain ⟨a,c,d⟩ := bisect_ok e n 0 n
  obtain ⟨f,h,l⟩ := e.results b.value.position
  simp only [decision,Flow.decidePrefix]
  rw [a,c,f,h]
  refine ⟨rfl,rfl,?_⟩
  dsimp only [b,n,idealLocate,expected,account] at d l ⊢
  omega

theorem prefix_ok (h : Suitable A μ g)
    (v : p.Valid g.base w.plan.row w.matrix) (storage limit : ℕ) (xs : List (Bid D I K)) :
    Paid μ g p (search μ g storage limit xs) (choosePrefix A μ g p storage limit xs) := by
  let fuel := Flow.reserve storage (lengthRun hs).value rq.interval limit
  have a := decide_ok (trial_law h v limit fuel xs)
  refine ⟨a.value,a.rounds,?_⟩
  have t := a.cost
  dsimp only [search,choosePrefix,fuel] at t ⊢
  omega


end Hardware

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

