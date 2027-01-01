import FastLDMI.Blocking.Pipe.Tier.LiteAdapted

/-! The initial port produces two hot pointers. The unpacking and terminal ports resolve the last cold pointer using their own already delivered inbox. -/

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
open Hardware
namespace Hardware

variable {m₁ n₁ : ℕ} {Y₀ : Type}

def listen (a : Lite.Layout I q) (A : I → I → K)
    {p : Driver I (Mail X I K) Q R} (k : Flow.Controller m₁ n₁ p)
    (o : Recorder I (Mail X I K) Q Y₀) :
    Chip I K (arrival A X) (Cable.bare I Q) :=
  adapt k (unwrap a.area) id o

def listen_ok (a : Lite.Layout I q) (A : I → I → K)
    {p : Driver I (Mail X I K) Q R} (k : Flow.Controller m₁ n₁ p)
    (o : Recorder I (Mail X I K) Q Y₀) :
    Realizes a.area A k (listen a A k o) :=
  adapt_ok (α:=arrival A X) (β:=Cable.bare I Q) a.area A k (unwrap a.area) id o
    (fun h f => settle a h f) (fun _ _ => rfl)

def opening (A : I → I → K) {p : Driver I P (Mail X I K) R}
    (k : Flow.Controller m₁ n₁ p) :
    Chip I K (Cable.bare I P) (arrival A X) :=
  adapt k (fun _ => id) (fun x => carrying x none) (flags ..)

def opening_ok (a : Domain I) (A : I → I → K) {p : Driver I P (Mail X I K) R}
    (k : Flow.Controller m₁ n₁ p) :
    Realizes a A k (opening A k) :=
  adapt_ok (α:=Cable.bare I P) (β:=arrival A X) a A k (fun _ => id)
    (fun x => carrying x none) (flags ..) (fun _ h => Eq.symm h)
    (fun _ _ => ⟨fun _ h => by contradiction,rfl⟩)


end Hardware

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

