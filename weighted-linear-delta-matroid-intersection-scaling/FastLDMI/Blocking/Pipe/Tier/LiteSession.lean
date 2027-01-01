import FastLDMI.Blocking.Pipe.Tier.LiteRecall

/-! One service-parametric decision and replay. This is a deterministic operational relation on the physical devices and has no logical transcript in its definition. -/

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

def sealResult (A : I → I → K) (μ : List X) (g : Pilot w rq hs) (xs : List (Bid D I K))
    (u : Result (Decision I D × Inbox I K)) (v : Result (Compact I X K)) :
    Artifact D I X K :=
  let n := warmup A μ g D
  let x := copyBefore u.value.1.position xs
  ⟨(u.value.1,v.value),u.cost+x.cost+n.cost+v.cost+receiptCost⟩

def Finish (A : I → I → K) (μ : List X) (g : Pilot w rq hs) (xs : List (Bid D I K))
    (u : Result (Decision I D × Inbox I K)) (z : Artifact D I X K) :=
  let x := copyBefore u.value.1.position xs
  ∃ y, Recall A μ g u.value.2 x.value u.value.1.answer y ∧ z = sealResult A μ g xs u y

def Session (A : I → I → K) (μ : List X) (g : Pilot w rq hs) (p : Backend I K D)
    (storage limit : ℕ) (xs : List (Bid D I K))
    (z : Artifact D I X K) (b : Result (List p.port.Table)) :=
  let v := choosePrefix A μ g p storage limit xs
  Finish A μ g xs v.1 z ∧ b = v.2

variable {z z' : Artifact D I X K}
    {b b' : Result (List p.port.Table)}

theorem Session.unique (a : Session A μ g p storage limit xs z b)
    (c : Session A μ g p storage limit xs z' b') :
    z = z' ∧ b = b' := by
  have eq := a.2.trans c.2.symm
  obtain ⟨_,x,rfl⟩ := a.1
  obtain ⟨_,y,rfl⟩ := c.1
  rw [x.unique y]
  exact ⟨rfl,eq⟩

theorem Session.change (a : Session A μ g p storage limit xs z b)
    (e : p.port.Same p₁.port) :
    ∃ c, Session A μ g p₁ storage limit xs z c := by
  refine ⟨_,?_,rfl⟩
  rw [←choosePrefix_same e]
  exact a.1

theorem Session.invoice (a : Session A μ g p storage limit xs z b)
    (h : Suitable A μ g) (v : p.Valid g.base w.plan.row w.matrix) :
    b = Numeric.walk p.invoice z.value.1.record := by
  have t := prefix_ok h v storage limit xs
  rw [a.2,t.rounds]
  obtain ⟨_,_,rfl⟩ := a.1
  simp only [sealResult,t.value]


end Hardware

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

