import FastLDMI.Blocking.Pipe.Tier.LiteGear

/-! Charged desk actions return both the next register state and the compact replay record. No later computation needs an earlier mutable table. -/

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

structure Parcel {X : Type} [LinearOrder X] {d : Arms.Dag.Order X}
    (q : Room d) (I K : Type) where
  gear : Gear I X K
  locker : Locker q I K
  cold : X → Option I
  pending : List (Option I)
  record : List (Stroke I X K)
  pulse : Pulse I (Mail X I K)

namespace Parcel

def station (y : Parcel q I K) (F : Finset I) : Station q I K :=
  ⟨y.gear,y.locker,F,y.cold,y.pending⟩

structure Same (H : Finset I) (y : Parcel q I K) (s : Cu)
    (t : KeyState I X) (marks : List Mk) : Prop where
  gear : y.gear = Gear.pack H s
  locker : y.locker.Stores (tape s)
  cold : y.cold = t.1
  pending : y.pending = t.2
  record : y.record = marks

def Responds (w : Zone I X K) (cold : X → Option I) (ps : Ps) (s : Cu)
    (y : Parcel q I K) :=
  ∃ u, rawNext w ps s = some (y.pulse,u) ∧
    Same w.H y u (rawKeys w (cold,ps) s) (paidStroke w ps s)

def Deposits (w : Zone I X K) (cold : X → Option I) (ps : Ps) (s : Cu)
    (z : Sh) (y : Parcel q I K) :=
  Same w.H y (takeInput w.T z s) (admissionBits cold s z.1,ps) (takeIn s z.1)

def surcharge (q : Room d) (e : Pulse I Ml) :=
  if e.whole then 512*(q.interval*q.term) else 0

def Fast (r : Result (Parcel q I K)) :=
  r.cost ≤ 20000*q.term + surcharge q r.value.pulse

theorem Fast.short {r : Result (Parcel q I K)} (n : r.cost ≤ 20000*q.term) : Fast r :=
  n.trans (Nat.le_add_right _ _)

theorem Fast.bound {r : Result (Parcel q I K)} (h : Fast r) :
    r.cost ≤ Flow.units q.interval r.value.pulse.bill * (50000*q.term) := by
  refine h.trans ?_
  simp only [Flow.units,Pulse.bill,surcharge]
  cases r.value.pulse.whole <;> simp only [Bool.false_eq_true,Bool.toNat_true,Bool.toNat_false,if_false,if_true,mul_zero,
    mul_one,Nat.add_mul,one_mul]
  all_goals ring_nf;omega

end Parcel

namespace Station

def encode (H : Finset I) (u : Locker q I K) (s : Physical I X K) :
    Station q I K := ⟨Gear.pack H s.1.2,u,s.1.1,s.2.1,s.2.2⟩

def Coupled (w : Zone I X K) (q : Room w.plan.slot) (r : Physical I X K)
    (s : Station q I K) :=
  LocalDesk w r ∧ ∃ u : Locker q I K, u.Stores (tape r.1.2) ∧ s = encode w.H u r

def start (w : Zone I X K) (q : Room w.plan.slot) (μ : List X) :
    Result (Station q I K) :=
  let v := Locker.start w q μ
  ⟨⟨.idle (view w.H w.plan.base),v.value,∅,frozen w.plan,[]⟩,
    callWith 3+v.cost+localOps 6 0 7+w.H.card*(readNode 2+test1+fetch1+store1+pass1)⟩

theorem start_ok (g : Scheme w.T w.H w.plan.base w.matrix)
    (q : Room w.plan.slot) (μ : List X) :
    Coupled w q (prepared w μ) (start w q μ).value :=
  ⟨local_initial g μ,_,Locker.start_ok w q μ,rfl⟩

theorem start_cost (w : Zone I X K) (q : Room w.plan.slot) (μ : List X) :
    (start w q μ).cost ≤ 300*(w.dex.len+w.H.card+1) := by
  have := Locker.start_cost w q μ
  simp only [start,localOps]
  scalar_charges

end Station

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

