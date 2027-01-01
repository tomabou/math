import FastLDMI.Blocking.Pipe.Tier.LiteMail

/-! Canonical resident representation. Cold slots contain zero pointers and a row address. The recursive maps here describe the representation invariant and are never evaluation passes. -/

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

def opaqueRow (k : Option I) (x : I → K) : I → K :=
  match k with
  | some _ => 0
  | none => x

def masked (c : X → Option I) (u : Locker q I K) : Locker q I K :=
  {u with val := fun a => opaqueRow (c a) (u.val a)}

def hidden (ps : (List (Option I))) (v : (Hook I X K)) : (Hook I X K) :=
  match v with
  | .stop => .stop
  | .tie a b h => .tie a b (hidden ps h)
  | .resume a t x h => .resume a t (opaqueRow (ps.headD none) x) (hidden ps.tail h)

def closed (ps : (List (Option I))) : (Gear I X K) → (Gear I X K)
  | .walk p sk e t x h => .walk p sk e t (opaqueRow (ps.headD none) x) (hidden ps.tail h)
  | .pop p sk e h => .pop p sk e (hidden ps h)
  | v => v

def sealed (s : Station q I K) : Station q I K :=
  {s with locker := masked s.cold s.locker, gear := closed s.pending s.gear}

def cover (a b : Option I) (x : (Mail X I K)) :=
  {x with x := opaqueRow a x.x, y := opaqueRow b x.y}

def internal (c : X → Option I) (ps : (List (Option I))) (m : (Mail X I K)) :=
  cover (ps.headD none) (c m.anchor) m

def packet (c : X → Option I) (ps : (List (Option I))) (z : Parcel q I K) : Parcel q I K :=
  {z with
    locker := masked z.cold z.locker
    gear := closed z.pending z.gear
    pulse := relayPulse (internal c ps) z.pulse}

def pack (c : X → Option I) (ps : (List (Option I))) (z : Result (Parcel q I K)) :=
  MM.Result.mk (packet c ps z.value) z.cost

theorem masked_val (u : Locker q I K) (cold : X → Option I) (a : X) :
    (masked cold u).val a = opaqueRow (cold a) (u.val a) := rfl

theorem masked_place (u : Locker q I K) (cold : X → Option I) (a : X) (ls : List X)
    (x : I → K) (z : Bool) :
    ((masked cold u).place a ls x z).value = masked (warm cold a) (u.place a ls x z).value := by
  simp only [masked,Locker.place,warm]
  congr 1
  funext b
  by_cases p : b = a
  · subst b;simp [opaqueRow]
  simp [p]


end Station

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

