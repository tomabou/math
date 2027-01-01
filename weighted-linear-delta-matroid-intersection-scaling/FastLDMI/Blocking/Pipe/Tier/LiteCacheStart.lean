import FastLDMI.Blocking.Pipe.Tier.LiteCacheSend

/-! Initialization requires only the static key addresses. All cold fields are zero and the entire directory is freshly funded. -/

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

theorem pack_base (c : Machine I X) (T : Finset I) (A : I → I → K) :
    (c.baseTable T (0 : I → I → K)).val =
      fun a => opaqueRow (frozen c a) ((c.baseTable T A).val a) := by
  funext a
  simp only [Machine.baseTable,frozen,rowTable]
  split <;> rfl

theorem pack_start (w : Zone I X K) (q : Room w.plan.slot) (μ : List X) :
    start (use w 0) q μ =
      MM.Result.mk (sealed (start w q μ).value) (start w q μ).cost := by
  simp only [start,sealed,closed,masked,Locker.start]
  have k := pack_base w.plan w.T w.matrix
  rw [←k]
  rfl

def balance (s : Station q I K) := s.locker.names.credit

theorem sealed_balance (s : Station q I K) : balance (sealed s) = balance s := rfl

theorem fresh_balance (w : Zone I X K) (q : Room w.plan.slot) (μ : List X) :
    balance (start w q μ).value = 0 :=
  (Registry.create_ok q _ _).2.2.1


end Station

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

