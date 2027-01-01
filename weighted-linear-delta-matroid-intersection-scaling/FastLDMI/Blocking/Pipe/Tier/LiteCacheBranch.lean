import FastLDMI.Blocking.Pipe.Tier.LiteCacheLoad
import FastLDMI.Blocking.Pipe.Tier.LiteCredit

/-! Off-diagonal branch arithmetic and subsequent sibling setup use only the restricted cache. The row write simultaneously clears its cold key. -/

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

theorem pack_root (s : Stage w rq) (u : Locker rq I K) (cold : X → Option I)
    (ps : (List (Option I))) (p : I → I) (j : (Packet I X K)) (l : (Trail I X K)) (k : I) :
    Parcel.rootFork s (masked cold u) cold p j l k =
      pack cold ps (Parcel.rootFork s u cold p j l k) := by
  simp only [Parcel.rootFork,masked_place]
  rfl

theorem pack_side (s : Stage w rq) (u : Locker rq I K) (cold : X → Option I)
    (ps : (List (Option I))) (p : I → I) (z : Mini I K) (e : X) (l : (Trail I X K)) (k : I) :
    Parcel.sideFork s (masked cold u) cold p z e l k =
      pack cold ps (Parcel.sideFork s u cold p z e l k) := by
  simp only [Parcel.sideFork,masked_place]
  split <;> rfl

theorem pack_branch (s : Stage w rq) (u : Locker rq I K) (cold : X → Option I)
    (ps : (List (Option I))) (j : (Duty I X K)) (k : I) (h : (use w A).paid = w.paid) :
    Parcel.branch (readAt s A) (masked cold u) cold j k =
      pack cold ps (Parcel.branch s u cold j k) := by
  rcases j with ⟨p,t,l⟩
  cases t with
  | root j => exact pack_root s u cold ps p j l k
  | inner z e =>
    refine Eq.trans ?_ (pack_side s u cold ps p z e l k)
    simp only [Parcel.branch,Parcel.sideFork,h]
    rfl

theorem pack_ascend (w : Zone I X K) (u : Locker q I K) (cold : X → Option I)
    (ps : (List (Option I))) (p : I → I) (U : Finset I) (l : (Trail I X K))
    (h : (use w A).paid = w.paid) :
    Parcel.ascend (use w A) (masked cold u) cold ps p U l =
      pack cold ps (Parcel.ascend w u cold ps p U l) := by
  cases l with
  | stop => rfl
  | second f k r => cases r <;> rfl
  | first f k r =>
    cases f
    · rfl
    simp only [Parcel.ascend,Parcel.spawn,h]
    rfl


end Station

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

