import FastLDMI.Blocking.Pipe.Tier.LiteDecisionLaw

/-! Physical replay on the retained cache. Each local device emits its records during the run, and gathering the buffers costs its own explicit traversal. -/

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

variable {m : Inbox I K} {win : Bool} {x y : Result (Compact I X K)}

def gather (A : I → I → K) (g : Pilot w rq hs) (D : Type)
    (x : Result (wheels A g D).Reports) :=
  let r := readReports A g D x.value
  MM.Result.mk r.value (x.cost+r.cost)

def Recall (A : I → I → K) (μ : List X) (g : Pilot w rq hs)
    (m : Inbox I K) (xs : List (Bid D I K)) (win : Bool) (r : Result (Compact I X K)) :=
  ∃ e, (wheels A g D).Plays m (warmup A μ g D).value xs win e ∧ r = gather A g D e

theorem Recall.unique (a : Recall A μ g m xs win x) (b : Recall A μ g m xs win y) : x = y := by
  obtain ⟨_,a,rfl⟩ := a
  obtain ⟨_,b,rfl⟩ := b
  rw [a.unique b]

theorem recall_ok (h : Suitable A μ g) (v : Secured μ g m xs win x) :
    ∃ y, Recall A μ g m xs win y ∧ y.value = x.value ∧ y.cost ≤ 128*x.cost := by
  obtain ⟨n,ln,k⟩ := h.phases
  obtain ⟨bill,sheet,j,l,rfl⟩ := v
  obtain ⟨e,a,d,t⟩ := played (together A μ D g h.common h.diag) (inbox:=m)
    (C:=bill.columns) l (WiringPlan.move (warmup_ready D g h.common h.diag h.order k) (empty_subset _))
    ((Cable.bare_iff _).mpr (Eq.refl xs)) j Subset.rfl
  refine ⟨_,⟨_,a,rfl⟩,?_⟩
  rw [warmup_zero,Nat.add_zero] at t
  simp only [gather,d,reports_match,writeOut]
  refine ⟨trivial,?_⟩
  omega


end Hardware

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

