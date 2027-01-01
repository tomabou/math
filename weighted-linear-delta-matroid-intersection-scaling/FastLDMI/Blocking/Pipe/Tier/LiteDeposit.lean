import FastLDMI.Blocking.Pipe.Tier.LiteAdmission

/-! After verification of a fork shipment, only a position in the current slab may enter its pending mask. -/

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

def intake (p : Du) : Chit I X K → Gr
  | .fork k => .branch p k
  | _ => .bottom p

def consume (p : Du) (n : ℕ) (U : Finset I) : Chit I X K → Gr
  | .fork k => .swallow p (n+1) (insert k U)
  | _ => match n with
    | 0 => .confirm p U
    | n+1 => .swallow p n U

def verifyOps :=
  localOps 15 6 8+3*fetch1+callWith 3+arith1+store1+formNode 5

def deposit (T : Finset I) (u : Locker q I K) (cold : X → Option I) (ps : Ps)
    (z : Sh) : Gr → Result Pc
  | .idle p => idle p u cold ps z.1
  | .read j =>
    ⟨⟨intake j (certify T j.color z),u,cold,ps,[],pause⟩,verifyOps⟩
  | .swallow j n U =>
    ⟨⟨consume j n U (certify T j.color z),u,cold,ps,[],pause⟩,verifyOps⟩
  | v => ⟨⟨v,u,cold,ps,[],pause⟩,verifyOps⟩

theorem certified (h : Ticket H cell) (T : Finset I) (φ : I → I) :
    certify T (view H φ) cell = certify T φ cell := by
  rcases cell with ⟨t,r⟩
  cases t with
  | fork k => simp [certify,visible (show k ∈ H from h)]
  | _ => rfl

theorem deposit_ok (w : Zone I X K) (r : Ticket w.H cell)
    (h : l₀.Stores (tape src)) (cold : X → Option I) (ps : Ps) :
    Deposits w cold ps src cell
      (deposit w.T l₀ cold ps cell (Gear.pack w.H src)).value := by
  cases src with
  | idle => exact idle_ok h w .. 
  | read j M =>
    simp only [Gear.pack,deposit,Duty.pack,certified r]
    rw [Deposits,takeInput]
    cases certify w.T j.φ cell <;> exact ⟨rfl,h,rfl,rfl,rfl⟩
  | swallow j M t U =>
    simp only [Gear.pack,deposit,Duty.pack,certified r]
    rw [Deposits,takeInput]
    cases certify w.T j.φ cell <;> cases t <;> exact ⟨rfl,h,rfl,rfl,rfl⟩
  | _ => exact ⟨rfl,h,rfl,rfl,rfl⟩

theorem deposit_cost (T : Finset I) (u : Locker q I K) (cold : X → Option I) (ps : Ps)
    (z : Sh) (g : Gr) : (deposit T u cold ps z g).cost ≤ 1500*q.term := by
  have t : verifyOps ≤ 1500*q.term := by
    have := q.one
    unfold verifyOps localOps
    scalar_charges
  cases g with
  | idle => exact idle_cost ..
  | _ => exact t


end Parcel

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

