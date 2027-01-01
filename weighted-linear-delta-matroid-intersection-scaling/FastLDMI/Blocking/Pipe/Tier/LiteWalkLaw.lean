import FastLDMI.Blocking.Pipe.Tier.LiteWalk

/-! A descent records the same chosen address and tests the same field entries as the warm desk. -/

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

namespace Parcel


theorem walk_ok (w : Zone I X K) {rq : Room w.plan.slot} {u : Locker rq I K}
    (h : u.Stores M) (cold : X → Option I) (ps : (List (Option I))) (p : (TaskB I X K)) (sk : Bool)
    (e : X) (a : Option X) (x : I → K) (l : (Hook I X K)) :
    Responds w cold ps (.walk p M sk e a x l)
      (walk w u (Duty.pack w.H p) cold ps sk e a x l).value := by
  simp only [Responds,rawNext,dispatchWalk,rawKeys,descendBits,paidStroke,pickOut,
    walk,h.proxy,seek_eq h,h.val,h.child]
  cases d : (w.plan.deck M e).scan M.book (weak w.plan w.matrix x (ps.headD none)) with
  | none => exact ⟨_,rfl,⟨rfl,h.bump,rfl,rfl,rfl⟩⟩
  | some i => exact ⟨_,rfl,⟨rfl,h,rfl,rfl,rfl⟩⟩


end Parcel

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

