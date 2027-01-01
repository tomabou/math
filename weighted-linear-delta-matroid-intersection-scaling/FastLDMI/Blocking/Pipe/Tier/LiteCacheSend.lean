import FastLDMI.Blocking.Pipe.Tier.LiteCacheRender

/-! An outgoing message carries the addresses needed for release. Stroke data are emitted directly by the resident instruction at exactly the same time. -/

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

structure Dispatch (X I K : Type) where
  raw : (Mail X I K)
  left : Option I
  right : Option I

def tag (c : X → Option I) (ps : (List (Option I))) (m : (Mail X I K)) : Dispatch X I K :=
  ⟨m,ps.headD none,c m.anchor⟩

def dispatch (c : X → Option I) (ps : (List (Option I))) (m : (Mail X I K)) : Dispatch X I K :=
  tag c ps (internal c ps m)

def residentOut (b : Stage w rq) (D : I → I → K) (m : Inbox I K) (s : Station rq I K) :
    Result (Output I (Dispatch X I K) (Station rq I K) × List (Stroke I X K)) :=
  match residentSent b D m s with
  | none => ⟨(none,[]),outTime⟩
  | some v =>
    let r := v.value
    let e := relayPulse (tag s.cold s.pending) r.pulse
    ⟨(some (e,r.station s.stock),r.record),outTime+v.cost⟩

theorem pack_out (b : Stage w rq) (diag : block w.H A = w.diag)
    (v : holds b.toLayout w.matrix m₀ C) (u : Authorized w rq C E slot) :
    residentOut b A m₀ (sealed slot) =
      MM.Result.mk (relayOut (dispatch slot.cold slot.pending) sealed (outbound b slot).value.1,
        (outbound b slot).value.2) (outbound b slot).cost := by
  simp only [residentOut,pack_sent b diag v u,outbound]
  cases sent b slot with
  | none => rfl
  | some v =>
    simp only [Option.map_some,relayOut,relayPulse,pack,packet,Option.map_map]
    rfl


end Station

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

