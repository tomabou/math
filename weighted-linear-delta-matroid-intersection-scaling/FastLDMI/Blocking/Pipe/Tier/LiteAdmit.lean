import FastLDMI.Blocking.Pipe.Tier.LiteOpaque

/-! Admit a row only on the first use of its local key. Existing delayed slots keep their addresses. -/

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










variable {l₀ : Locker q I K} {l₁ : Locker rq I K}
    {slot : Station rq I K} {tag₀ : Option X} {sk : Bool} {loan : Option (X × X)}
    {b₀ : Stage w rq} {t₀ : Duty I X K} {gear : Gear I X K}
variable {G C E C₁ E₁ : Finset I} {κ κ₁ : Option I}
    {st₁ : Station rq I K} {p₁ : Physical I X K}
    {u₁ : Locker rq I K} {m₀ : Station.Inbox I K}
namespace Station

def admitted (u : Locker q I K) (cold : X → Option I) (a : X) :=
  if a ∈ u.used then cold else warm cold a

theorem admit_val (u : Locker q I K) (cold : X → Option I) (a : X) (x : I → K) :
    ((masked cold u).admit a x).value =
      masked (admitted u cold a) (u.admit a x).value := by
  simp only [Locker.admit,admitted,show (masked cold u).used = u.used from rfl]
  split
  · rfl
  exact masked_place ..

theorem admit_cost (u : Locker q I K) (cold : X → Option I) (a : X) (x : I → K) :
    ((masked cold u).admit a x).cost = (u.admit a x).cost := by
  simp only [Locker.admit,show (masked cold u).used = u.used from rfl]
  split <;> rfl

theorem admitted_twice (u : Locker q I K) (cold : X → Option I) (j : (Packet I X K)) :
    admitted (u.admit j.a j.x).value (admitted u cold j.a) j.b =
      (Parcel.register cold u j).value := by
  simp only [admitted,Locker.admit,Parcel.register,Locker.place]
  by_cases a : j.a ∈ u.used
  · by_cases b : j.b = j.a
    · simp [a,b]
    simp [a,b]
  simp [a,or_comm]

theorem packet_val (u : Locker q I K) (cold : X → Option I) (j : (Packet I X K)) :
    ((masked cold u).packet j).value =
      masked (Parcel.register cold u j).value (u.packet j).value := by
  simp only [Locker.packet,admit_val,admitted_twice]

theorem packet_cost (u : Locker q I K) (cold : X → Option I) (j : (Packet I X K)) :
    ((masked cold u).packet j).cost = (u.packet j).cost := by
  simp only [Locker.packet,admit_cost,admit_val]

theorem pack_idle (u : Locker q I K) (cold : X → Option I) (ps : (List (Option I))) (p : I → I)
    (x : Chit I X K) :
    Parcel.idle p (masked cold u) cold ps x = pack cold ps (Parcel.idle p u cold ps x) := by
  cases x with
  | item j f =>
    cases f <;> simp only [Parcel.idle,packet_val,packet_cost] <;> rfl
  | _ => rfl


end Station

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

