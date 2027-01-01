import FastLDMI.Blocking.Pipe.Tier.LiteNewRowLaw

/-! Dispatch a physical action by the compact control tag. Each branch includes all mutation and replay work. -/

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


def render (b : Stage w rq) (u : Locker rq I K) (cold : X → Option I) (ps : (List (Option I))) :
    (Gear I X K) → Option (Result (Parcel rq I K))
  | .start p => some (choose w.plan u p cold)
  | .branch p k => some (branch b u cold p k)
  | .bottom p => some (bottom b u p cold)
  | .flat p a d => some (flat b u p cold a d)
  | .walk p sk e t x h => some (walk w u p cold ps sk e t x h)
  | .pop p sk e h => some (pop u p cold ps sk e h)
  | .confirm p U => some (confirm w.plan u p cold ps U)
  | .back p tr U => some (ascend w u cold ps p U tr)
  | _ => none

theorem render_cost (b : Stage w rq) (u : Locker rq I K) (cold : X → Option I)
    (ps : (List (Option I))) (g : (Gear I X K)) :
    ∀ t ∈ render b u cold ps g, Fast t := by
  cases g <;> simp only [render,Option.mem_def,Option.some.injEq,
    reduceCtorEq,forall_eq',false_implies,implies_true]
  · exact choose_cost ..
  · exact branch_cost ..
  · exact bottom_cost ..
  · exact flat_cost ..
  · exact walk_cost b ..
  · exact pop_cost ..
  · exact confirm_cost ..
  exact ascend_cost b ..

def Sent (w : Zone I X K) (cold : X → Option I) (ps : (List (Option I))) (s : (Cursor I X K)) :
    Option (Result (Parcel q I K)) → Prop
  | none => rawNext w ps s = none ∧ paidStroke w ps s = []
  | some r => Responds w cold ps s r.value

theorem render_ok (b : Stage w rq) (h : l₁.Stores (tape src))
    (s : Care w.plan w.T w.matrix src) (cold : X → Option I) (ps : (List (Option I))) :
    Sent w cold ps src (render b l₁ cold ps (Gear.pack w.H src)) := by
  cases src with
  | idle | read | swallow => exact ⟨rfl,rfl⟩
  | start => exact choose_ok w h ..
  | branch => exact branch_ok b h s.2.1.scheme s.2.2.2 s.2.2.1 ..
  | bottom => exact bottom_ok b h s.2.2 ..
  | flat => exact flat_ok b h ..
  | walk => exact walk_ok w h ..
  | pop => exact pop_ok h w ..
  | confirm => exact confirm_ok h w ..
  | back => exact ascend_ok h s.2.1 s.2.2.1 s.2.2.2 ..


end Parcel

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

