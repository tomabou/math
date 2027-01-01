import FastLDMI.Blocking.Pipe.Tier.LiteCacheBranch

/-! A descent compares a cold left pointer using only the installed diagonal block. Both the resume stack and the emitted pair retain their two opacity bits. -/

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

theorem weak_view (w : Zone I X K) (x : I → K) (m : Option I)
    (h : block w.H A = w.diag) :
    weak w.plan A (opaqueRow m x) m = weak w.plan w.matrix x m := by
  cases m with
  | none => rfl
  | some i => exact congrFun h i

theorem seek_masked (c : Machine I X) (u : Locker q I K) (e : X)
    (cold : X → Option I) (x : I → K) :
    seek (Parcel.deck c (masked cold u) e) (masked cold u).index x =
      seek (Parcel.deck c u e) u.index x := rfl

theorem pack_walk (w : Zone I X K) (u : Locker q I K) (p : (Duty I X K))
    (cold : X → Option I) (ps : (List (Option I))) (sk : Bool) (e : X)
    (a : Option X) (x : I → K) (h : (Hook I X K)) (d : block w.H A = w.diag) :
    Parcel.walk (use w A) (masked cold u) p cold ps sk e a
        (opaqueRow (ps.headD none) x) (hidden ps.tail h) =
      pack cold ps (Parcel.walk w u p cold ps sk e a x h) := by
  have y : (use w A).plan = w.plan := rfl
  have z : (use w A).matrix = A := rfl
  simp only [Parcel.walk,y,z,weak_view w _ _ d,seek_masked]
  split <;> rfl


end Station

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

