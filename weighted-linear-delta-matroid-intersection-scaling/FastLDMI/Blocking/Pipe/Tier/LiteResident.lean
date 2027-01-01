import FastLDMI.Blocking.Pipe.Tier.LiteAdmit

/-! Resident-state equations for instructions that move opaque rows without opening them. -/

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

theorem pack_deposit (u : Locker q I K) (cold : X → Option I) (ps : (List (Option I))) (T : Finset I)
    (z : (Shipment I X K)) (g : (Gear I X K)) :
    Parcel.deposit T (masked cold u) cold ps z (closed ps g) =
      pack cold ps (Parcel.deposit T u cold ps z g) := by
  cases g with
  | idle => exact pack_idle ..
  | read p => simp only [closed,Parcel.deposit];cases certify T p.color z <;> rfl
  | swallow p n U =>
    simp only [closed,Parcel.deposit]
    cases certify T p.color z <;> cases n <;> rfl
  | _ => rfl

theorem pack_in (b : Stage w rq) (s : Station rq I K) (z : (Shipment I X K)) :
    inbound b (sealed s) z =
      MM.Result.mk (sealed (inbound b s z).value.1,(inbound b s z).value.2)
        (inbound b s z).cost := by
  simp only [inbound,sealed,pack_deposit]
  rfl

theorem pack_choose (u : Locker q I K) (cold : X → Option I) (ps : (List (Option I)))
    (p : (Duty I X K)) (c : Machine I X) :
    Parcel.choose c (masked cold u) p cold = pack cold ps (Parcel.choose c u p cold) := by
  have m : (masked cold u).key = u.key := rfl
  have n : (masked cold u).proxy = u.proxy := rfl
  simp only [Parcel.choose,m,n]
  split_ifs <;> rfl

theorem pack_pop (u : Locker q I K) (cold : X → Option I) (ps : (List (Option I)))
    (p : (Duty I X K)) (e : X) (sk : Bool) (h : (Hook I X K)) :
    Parcel.pop (masked cold u) p cold ps sk e (hidden ps h) =
      pack cold ps (Parcel.pop u p cold ps sk e h) := by
  cases h with
  | stop => cases sk <;> rfl
  | _ => rfl

theorem pack_confirm (u : Locker q I K) (cold : X → Option I) (ps : (List (Option I)))
    (p : (Duty I X K)) (c : Machine I X) (U : Finset I) :
    Parcel.confirm c (masked cold u) p cold ps U =
      pack cold ps (Parcel.confirm c u p cold ps U) := rfl


end Station

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

