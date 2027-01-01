import FastLDMI.Blocking.Pipe.Tier.LiteTrialChainSame

/-! Every unsuccessful and successful turn pays for its own restart and its own numeric callback tree. The proof is by arbitrary search depth. -/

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

def idealLocate (μ : List X) (g : Pilot w rq hs) (limit budget : ℕ)
    (xs : List (Bid D I K)) :=
  Flow.locateRun w.dia (w₀:=engine μ g D) rq.interval (compiled μ g D) limit budget xs

theorem bisect_ok (e : TrialLaw μ g p limit budget xs r) (n i j : ℕ) :
    let a := bisection r n i j
    let b := idealLocate μ g limit budget xs n i j
    a.1.value = b.value ∧
    a.2 = Numeric.walk p.invoice b.value.record ∧
    a.1.cost ≤ 128*(b.cost+previous μ g b.value.record) := by
  induction n generalizing i j with
  | zero =>
    refine ⟨rfl,rfl,?_⟩
    simp only [bisection,idealLocate,Flow.locateRun]
    omega
  | succ n ih =>
    dsimp only [idealLocate]
    rw [bisection,Flow.locateRun]
    split
    · let x := expected μ g limit budget xs (midpoint i j)
      let z := Conveyor.choose i j x.value.answer
      obtain ⟨v,t,pay⟩ := e.results (midpoint i j)
      obtain ⟨a,b,c⟩ := ih z.1 z.2
      dsimp only
      rw [v,t]
      dsimp only
      rw [a,b]
      refine ⟨rfl,rfl,?_⟩
      dsimp only [idealLocate,expected,x,z,previous] at c pay ⊢
      omega
    refine ⟨rfl,rfl,?_⟩
    dsimp only
    omega


end Hardware

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

