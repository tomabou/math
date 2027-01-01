import FastLDMI.Blocking.Pipe.Tier.LiteSession

/-! The logical search bounds the complete CPU execution. A callback transcript fixes the result for every implementation satisfying the numeric provider contract. -/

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

variable {z z' : Artifact D I X K}

theorem session_ok (h : Suitable A μ g) (v : p.Valid g.base w.plan.row w.matrix)
    (f : Produce μ g storage limit xs z) :
    ∃ y b, Session A μ g p storage limit xs y b ∧ y.value = z.value ∧ y.cost ≤ 128*z.cost := by
  have t := prefix_ok h v storage limit xs
  obtain ⟨_,a,rfl⟩ := f
  obtain ⟨w',e,j,q⟩ := recall_ok h a
  refine ⟨_,_,⟨⟨w',?_,rfl⟩,rfl⟩,?_⟩
  · rw [t.value]
    exact e
  have d := t.cost
  dsimp only [sealResult,complete]
  rw [t.value,warmup_cost,j]
  refine ⟨rfl,?_⟩
  dsimp only
  omega

def Callback (A : I → I → K) (μ : List X) (g : Pilot w rq hs)
    (storage limit : ℕ) (xs : List (Bid D I K)) (z : Artifact D I X K) :=
  ∃ b, Session A μ g (Backend.virtual g.base w.plan.row w.matrix D) storage limit xs z b

theorem Callback.unique (a : Callback A μ g storage limit xs z)
    (c : Callback A μ g storage limit xs z') : z = z' :=
  let ⟨_,x⟩ := a
  let ⟨_,y⟩ := c
  (x.unique y).1

theorem callback_ok (h : Suitable A μ g) (f : Produce μ g storage limit xs z) :
    ∃ y, Callback A μ g storage limit xs y ∧ y.value = z.value ∧ y.cost ≤ 128*z.cost := by
  obtain ⟨y,b,s,e,t⟩ := session_ok h (Backend.virtual_ok _ _ _ D) f
  exact ⟨y,⟨b,s⟩,e,t⟩

theorem Callback.served (a : Callback A μ g storage limit xs z)
    (h : Suitable A μ g) (v : p.Valid g.base w.plan.row w.matrix) :
    Session A μ g p storage limit xs z (Numeric.walk p.invoice z.value.1.record) := by
  obtain ⟨_,x⟩ := a
  obtain ⟨b,f⟩ := x.change (p₁:=p) (fun r y z m => (v r z y m).symm)
  rw [←f.invoice h v]
  exact f


end Hardware

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

