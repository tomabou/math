import FastLDMI.Blocking.Pipe.Tier.LiteReadyStage

/-! Inductive readiness of the whole chain, including all arbitrary decision prefixes. -/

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

theorem wake_ready (D : Type) (u : TrackList w rq L hs)
    (c : common s u) (d : ∀ H ∈ hs, block H A = block H w.matrix)
    (o : StrictAnti w.plan.ord)
    (k : Cascade w.matrix w.sources w.plan μ w.ports cap L hs ln) :
    (wiring A μ D u c d).Ready ∅ (train w μ u).init (wake w A μ D u).value := by
  induction k with
  | bottom => cases u;cases c;exact ⟨rfl,trivial⟩
  | @push L H hs ln h e k ih =>
    cases u with
    | next b v =>
      have ⟨ha,hu⟩ := c
      subst s
      exact stage_ready b (d H (by simp)) _ h.scheme o
        (ih v hu (fun J a => d J (by simp [a])))

theorem warmup_ready (D : Type) (g : Pilot w rq hs)
    (c : common g.base.area g.body) (d : ∀ H ∈ hs, block H A = block H w.matrix)
    (o : StrictAnti w.plan.ord)
    (k : Cascade w.matrix w.sources w.plan μ w.ports cap w.live hs ln) :
    (together A μ D g c d).Ready ∅ (engine μ g D).init (warmup A μ g D).value :=
  ⟨rfl,rfl,wake_ready D g.body c d o k⟩


end Hardware

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

