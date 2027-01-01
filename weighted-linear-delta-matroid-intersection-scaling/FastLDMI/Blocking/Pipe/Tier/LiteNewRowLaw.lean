import FastLDMI.Blocking.Pipe.Tier.LiteNewRow

/-! Synchronize the row insertion even if a speculative name coincides with a previous slot. Read the active row only after the installation. -/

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


theorem flat_ok (l : Stage w rq) (h : l₁.Stores M) (p : (TaskB I X K))
    (cold : X → Option I) (ps : (List (Option I))) (a b : X) :
    Responds w cold ps (.flat p M a b)
      (flat l l₁ (Duty.pack w.H p) cold a b).value := by
  let e := M.spare.headD a
  have k := install_ok h w.plan a b e
  have m : (l.delta (l₁.val a) (l₁.val b)).value =
      (slope w.plan.row w.plan.H (M.book.val a) (M.book.val b),w.plan.delta M a b) := by
    rw [h.val,l.delta_ok];rfl
  simp only [Responds,rawNext,rawKeys,flatBits,paidStroke,giveOut,flatOut,flatB,launchB,
    flat,m,l.support_ok,h.spare]
  split
  · exact ⟨_,rfl,⟨rfl,h.combine a b,rfl,rfl,rfl⟩⟩
  simp only [e] at k
  rw [k.val]
  exact ⟨_,rfl,⟨rfl,k,rfl,rfl,rfl⟩⟩


end Parcel

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

