import FastLDMI.Blocking.Pipe.Tier.LiteAscend

/-! Return instructions never rescan a complete lane, including returns from nested second children. -/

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


theorem ascend_ok (h : l₀.Stores M) (g : Scheme w.T w.H φ w.matrix)
    (t : Track w.T w.H ctx) (v : V ⊆ w.H) (cold : X → Option I) (ps : (List (Option I))) :
    Responds w cold ps (.back φ M ctx V)
      (ascend w l₀ cold ps (view w.H φ) V (Trail.pack w.H ctx)).value := by
  cases ctx with
  | stop =>
    simp only [Trail.pack,ascend,Tag.cover_ok _ g v]
    exact ⟨_,rfl,⟨rfl,h,rfl,rfl,rfl⟩⟩
  | first f k r tr =>
    have e : k ∈ w.H := t.2.1
    simp only [Trail.pack,ascend,spawn_ok g e v]
    exact ⟨_,rfl,⟨rfl,h,rfl,rfl,rfl⟩⟩
  | second f k r U tr =>
    have e : k ∈ w.H := t.2.1
    have a : U ⊆ w.H := t.2.2.1
    simp only [Trail.pack,ascend,together_ok a v e]
    exact ⟨_,rfl,⟨rfl,refund_ok h r,rfl,rfl,rfl⟩⟩

theorem ascend_cost (b : Stage w rq) (u : Locker rq I K)
    (cold : X → Option I) (ps : (List (Option I))) (p : I → I) (V : Finset I) (tr : (Trail I X K)) :
    Fast (ascend w u cold ps p V tr) := by
  have s := b.small
  apply Fast.short
  cases tr <;> simp only [ascend,localOps]
  · have := Tag.cover_cost w.plan.row w.H p V;scalar_charges
  next f k r tr => have := spawn_cost w p k V f;scalar_charges
  next f k r U tr =>
    have := refund_cost u r
    have := together_cost w.H U V k
    scalar_charges

end Parcel

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

