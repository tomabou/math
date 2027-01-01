import FastLDMI.Blocking.Pipe.Tier.LiteParcel

/-! Admission warms only slots actually written. Both membership tests precede overwriting the used array. -/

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

variable {l₀ : Locker q I K} {l₁ : Locker rq I K}
    {slot : Station rq I K} {tag₀ : Option X} {sk : Bool} {loan : Option (X × X)}
    {b₀ : Stage w rq} {t₀ : Duty I X K} {gear : Gear I X K}
local notation "Gr" => Gear I X K
local notation "Du" => Duty I X K
local notation "Sc" => Scene I X K
local notation "Tr" => Trail I X K
local notation "Hook₀" => Hook I X K

namespace Parcel

local notation "Pc" => Parcel q I K

def register (cold : X → Option I) (u : Locker q I K) (j : Pk) : Result (X → Option I) :=
  let a := if j.a ∈ u.used then cold else warm cold j.a
  let b := if j.b ∈ u.used ∨ j.b = j.a then a else warm a j.b
  ⟨b,localOps 10 3 1+2*store1⟩

theorem register_ok (h : l₀.Stores M) (cold : X → Option I) (j : Pk) :
    (register cold l₀ j).value = installed cold M j := by
  simp only [register,h.used,installed,Conveyor.accept,Tape.admit,Memo.add]
  by_cases a : j.a ∈ M.book.used
  · by_cases b : j.b = j.a
    · simp [b,a]
    simp [a,b]
  simp only [a,if_false,mem_insert]
  simp only [or_comm]

def itemTime := localOps 12 2 8 + 2*formNode 4+push1+callWith 3+callWith 2

def idle (p : I → I) (u : Locker q I K) (cold : X → Option I) (ps : Ps) :
    Chit I X K → Result Pc
  | .item j f =>
    let a := register cold u j
    let b := u.packet j
    let v := if f then Gear.start ⟨p,.root j,.stop⟩ else .idle p
    ⟨⟨v,b.value,a.value,ps,[.issue j f],pause⟩,itemTime+a.cost+b.cost⟩
  | _ => ⟨⟨.idle p,u,cold,ps,[],pause⟩,localOps 8 3 7⟩

theorem idle_ok (h : l₀.Stores M) (w : Zone I X K)
    (cold : X → Option I) (ps : Ps) (φ : I → I) (z : Sh) :
    Deposits w cold ps (.idle φ M) z (idle (view w.H φ) l₀ cold ps z.1).value := by
  rcases z with ⟨a,t⟩
  cases a with
  | item j f =>
    cases f <;>
      exact ⟨rfl,h.packet j,register_ok h cold j,rfl,rfl⟩
  | leaf | fork => exact ⟨rfl,h,rfl,rfl,rfl⟩

theorem idle_cost (p : I → I) (u : Locker q I K) (cold : X → Option I) (ps : Ps)
    (t : Chit I X K) :
    (idle p u cold ps t).cost ≤ 1500*q.term := by
  have := q.one
  cases t with
  | item j f =>
    have := u.packet_cost j
    simp only [idle,register,itemTime,localOps]
    scalar_charges
  | leaf | fork => simp only [idle,localOps];scalar_charges


end Parcel

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

