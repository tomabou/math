import FastLDMI.Blocking.Pipe.Tier.LiteCacheFlat

/-! Resident instruction decoder. The static installation may have its matrix field replaced by zero. Only the present tile and the cache parameter contribute entries. -/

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

def residentRender (s : Stage w rq) (D : I → I → K) (m : Inbox I K)
    (u : Locker rq I K) (cold : X → Option I) (ps : (List (Option I))) :
    (Gear I X K) → Option (Result (Parcel rq I K))
  | .start p => some (Parcel.choose w.plan u p cold)
  | .branch p k => some (Parcel.branch (w:=use w (cacheImage s.area m)) (rq:=rq) (readAt s (cacheImage s.area m)) u cold p k)
  | .bottom p => some (residentLow s m u p cold)
  | .flat p a d => some (residentFlat s m u p cold a d)
  | .walk p sk e t x h => some (Parcel.walk (use w D) u p cold ps sk e t x h)
  | .pop p sk e h => some (Parcel.pop u p cold ps sk e h)
  | .confirm p U => some (Parcel.confirm w.plan u p cold ps U)
  | .back p tr U => some (Parcel.ascend (use w (cacheImage s.area m)) u cold ps p U tr)
  | _ => none

theorem pack_render (s : Stage w rq) (diag : block w.H A = w.diag)
    (u : Locker rq I K) (c : X → Option I) (ps : (List (Option I))) (g : (Gear I X K))
    (v : holds s.toLayout w.matrix m₀ C) (j : w.stock ⊆ C)
    (r : Draws w.matrix C u.val c g) :
    residentRender (readAt s 0) A m₀ (masked c u) c ps (closed ps g) =
      (Parcel.render s u c ps g).map (pack c ps) := by
  have h := same_paid s.toLayout v j
  cases g with
  | idle | read | swallow => rfl
  | start => exact congrArg some (pack_choose ..)
  | branch p k => exact congrArg some (pack_branch s u c ps p k h)
  | bottom p => exact congrArg some (pack_bottom s c ps u p v r)
  | flat p a b => exact congrArg some (pack_flat s u c ps p a b v r.1 r.2)
  | walk => exact congrArg some (pack_walk w u _ c ps _ _ _ _ _ diag)
  | pop => exact congrArg some (pack_pop ..)
  | confirm => exact congrArg some (pack_confirm ..)
  | back => exact congrArg some (pack_ascend w u c ps _ _ _ h)

def residentSent (b : Stage w rq) (D : I → I → K) (m : Inbox I K) (s : Station rq I K) :=
  residentRender (readAt (granted b s.stock) 0) D m s.locker s.cold s.pending s.gear

theorem pack_sent (b : Stage w rq) (diag : block w.H A = w.diag)
    (v : holds b.toLayout w.matrix m₀ C) (u : Authorized w rq C E slot) :
    residentSent b A m₀ (sealed slot) = (sent b slot).map (pack slot.cold slot.pending) :=
  pack_render (granted b slot.stock) diag _ _ _ _ v u.prepaid u.draws


end Station

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

