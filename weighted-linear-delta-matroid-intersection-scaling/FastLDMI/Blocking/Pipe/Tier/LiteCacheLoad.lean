import FastLDMI.Blocking.Pipe.Tier.LiteResident

/-! A direct-address cache image, populated by previous numerical responses. The cache image may be incomplete outside the certified charged set. -/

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

def cacheImage (s : Domain I) (m : Inbox I K) (i : I) :=
  ((m i).map (Row.read s)).getD 0

theorem hit (a : Layout I q) (h : holds a A m₀ C) (p : i ∈ C) :
    cacheImage a.area m₀ i = A i := by
  rw [cacheImage,holds_read a h p]
  rfl

def openRow (Y : I → I → K) (k : Option I) (x : I → K) : I → K :=
  match k with
  | none => x
  | some i => Y i

theorem reheated (a : Layout I q) (h : holds a A m₀ C)
    (y : ∀ i, κ = some i → i ∈ C ∧ x = A i) :
    openRow (cacheImage a.area m₀) κ (opaqueRow κ x) = x := by
  cases κ with
  | none => rfl
  | some i =>
    obtain ⟨s,t⟩ := y _ rfl
    exact (hit a h s).trans t.symm

def use (w : Zone I X K) (M : I → I → K) : Zone I X K :=
  {w with matrix := M, backend := .resident}

def readAt (b : Stage w rq) (M : I → I → K) : Stage (use w M) rq :=
  ⟨b.toLayout,b.level,b.bound,b.tile,b.suffix,b.flag⟩

theorem same_paid (a : Layout I q) (h : holds a w.matrix m₀ C)
    (v : w.stock ⊆ C) :
    (use w (cacheImage a.area m₀)).paid = w.paid := by
  funext i
  change restricted w.stock _ i = restricted w.stock _ i
  unfold restricted
  split
  next r => exact hit a h (v r)
  rfl

theorem charge_paid (b : Stage w rq) (h : holds b.toLayout w.matrix m₀ C)
    (p : Authorized w rq C E slot) :
    (use (w.granted slot.stock) (cacheImage b.area m₀)).paid = (w.granted slot.stock).paid :=
  same_paid b.toLayout h p.prepaid


end Station

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

