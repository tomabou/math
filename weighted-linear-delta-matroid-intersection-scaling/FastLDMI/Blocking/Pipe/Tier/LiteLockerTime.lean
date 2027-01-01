import FastLDMI.Blocking.Pipe.Tier.LiteLocker

/-! The numerical desk charges registry operations after the credit adjustment, plus direct field and slot work. Its starting tables use the prepared per-stage records. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
noncomputable section
variable {I X Y K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i j k : I} {a b e : X} {x y : I → K} {φ ψ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X} {c : Machine I X}
    {m n t u v : ℕ}

variable [Fintype I] [Fintype X] {w : Zone I X K}
    {q : Room d} {s : Domain I} {D P Q R J : Type}
    {p : Driver I P Q R} {st : R} {g : P → R} {r : R} {ep : Pulse I Q}

open Flow
variable {rq : Room w.plan.slot} {σ : X → X} {l : Packet I X K} {sl : Lane I K}
    {f₀ : Face I X K} {ctx : TrailB I X K} {h₀ : Hook I X K}
    {M M₁ : ActiveTape X I K} {s₀ : TaskB I X K} {src dst : Cursor I X K}
    {p₀ : Physical I X K} {msg : Mail X I K} {tk : Chit I X K}
    {cell : Shipment I X K} {cold : X → Option I} {ps : List (Option I)}
    {μ : List X} {j₀ : Pulse I (Mail X I K)}
local notation "Pk" => Packet I X K
local notation "Sh" => Shipment I X K
local notation "Ta" => ActiveTape X I K
local notation "Cu" => Cursor I X K
local notation "Mk" => Stroke I X K
local notation "Ml" => Mail X I K
local notation "Tb" => TaskB I X K
local notation "Fa" => Face I X K
local notation "Ps" => List (Option I)

namespace Locker

def start (w : Zone I X K) (q : Room w.plan.slot) (μ : List X) :
    Result (Locker q I K) :=
  let b := w.plan.baseTable w.T w.matrix
  let r := Registry.create q b.key w.publicNames
  ⟨⟨r.value,b.used,b.val,μ,0⟩,callWith 3+r.cost+localOps 8 0 5⟩

theorem start_ok (w : Zone I X K) (q : Room w.plan.slot) (μ : List X) :
    Stores (start w q μ).value
      ⟨strip (w.plan.baseTable w.T w.matrix),w.publicNames,0,μ⟩ := by
  have h := Registry.create_ok q (w.plan.baseTable w.T w.matrix).key w.publicNames
  exact ⟨h.1,h.2.1,rfl,rfl,rfl,rfl⟩

theorem start_cost (w : Zone I X K) (q : Room w.plan.slot) (μ : List X) :
    (start w q μ).cost ≤ 240*(w.dex.len+1) := by
  have t := (Registry.create_ok q (w.plan.baseTable w.T w.matrix).key w.publicNames).2.2.2
  simp only [start,localOps,Zone.dex]
  scalar_charges

theorem proxy_cost (u : Locker q I K) (a : X) :
    (u.proxy a).cost ≤ 160*q.term := u.names.proxy_cost ..

theorem combine_cost (u : Locker q I K) (a b : X) :
    (u.combine a b).cost ≤ 560*q.term := by
  have t := (u.names.combine_ok a b).2.2
  have := q.one
  simp only [combine,localOps];scalar_charges

theorem place_cost (u : Locker q I K) (a : X) (ls : List X) (x : I → K) (z : Bool) :
    (u.place a ls x z).cost ≤ 560*q.term := by
  have t := (u.names.insert_ok a z).2.2
  have := q.one
  simp only [place,localOps];scalar_charges

theorem admit_cost (u : Locker q I K) (a : X) (x : I → K) :
    (u.admit a x).cost ≤ 600*q.term := by
  have t := u.place_cost a u.spare x false
  have := q.one
  simp only [admit,localOps];split <;> scalar_charges

theorem packet_cost (u : Locker q I K) (j : Pk) :
    (u.packet j).cost ≤ 1250*q.term := by
  have t := u.admit_cost j.a j.x
  have v := (u.admit j.a j.x).value.admit_cost j.b j.y
  have := q.one
  simp only [packet,localOps];scalar_charges

theorem bump_cost (u : Locker q I K) :
    u.bump.cost ≤ 32 := by simp only [bump,localOps];decide

end Locker

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

