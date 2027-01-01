import FastLDMI.Audit.Refund.Single

/-! # Returning through the worker stack -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Direct.Refund
open LDMI Control FastLDMI.Steps
open MM (Result)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 220000

variable {X : Type} [LinearOrder X] {d : Arms.Dag.Order X} {q : Room d}
    {c : Current X} {u : Registry q} {a : ℕ}
open Finset LDMI Micro Arms.Dag Spool
open Flow Hardware

variable {I K D P Q : Type} [Fintype I] [LinearOrder I] [Field K] [DecidableEq K]
    [Fintype X] {α : Cable I P} {β : Cable I Q} {dev : Chip I K α β}
    {w : Zone I X K} {rq : Room w.plan.slot}

open Station
set_option maxRecDepth 2400
set_option synthInstance.maxSize 2200
set_option linter.unusedSectionVars false

namespace Lock
variable (s : Workspace X)

def release (e : X) : Hook I X K → Batch X
  | .stop => .idle X (localOps 8 4 10)
  | .tie a b _ => (fuse s a b).join (.idle X (callWith 3 + localOps 14 4 12))
  | .resume a _ _ _ => (fuse s a e).join (.idle X (callWith 3 + localOps 15 4 14))

theorem pop (u : Locker q I K) (p : Duty I X K) (cold : X → Option I)
    (ps : List (Option I)) (sk : Bool) (e : X) (h : Hook I X K) :
    Posts (release s e h) u (Parcel.pop u p cold ps sk e h) := by
  cases h with
  | stop => exact Batch.billed_idle ..
  | tie a b h =>
    exact (combine s u a b).post _ rfl (by simp only [Parcel.pop];omega)
  | resume a t x h =>
    exact (combine s u a e).post _ rfl (by simp only [Parcel.pop];omega)

def confirmation (c : Machine I X) (p : Duty I X K) : Batch X :=
  (fuse s p.scene.left (p.scene.right c)).join
    (.idle X (callWith 3 + localOps 18 4 12))

theorem confirm (c : Machine I X) (u : Locker q I K) (p : Duty I X K)
    (cold : X → Option I) (ps : List (Option I)) (U : Finset I) :
    Posts (confirmation s c p) u (Parcel.confirm c u p cold ps U) :=
  (combine s u p.scene.left (p.scene.right c)).post _ rfl
    (by simp only [Parcel.confirm];omega)

def returned : Option (X × X) → Batch X
  | none => .idle X (localOps 2 1 0)
  | some (a,b) => (fuse s a b).join (.idle X (localOps 4 1 0 + callWith 3))

theorem refund (u : Locker q I K) (r : Option (X × X)) :
    Covers (returned s r) u (Parcel.refund u r) := by
  cases r with
  | none => exact Batch.billed_idle ..
  | some t =>
    have a := combine s u t.1 t.2
    unfold Covers at a
    simp only [Covers,returned,Parcel.refund]
    exact (a.extend _).move (by omega)

def ascent (w : Zone I X K) (p : I → I) (V : Finset I) : Trail I X K → Batch X
  | .stop =>
    .idle X (localOps 10 3 8 + callWith 4 + (Tag.cover w.plan.row w.H p V).cost)
  | .first f k _ _ =>
    .idle X (localOps 14 3 18 + callWith 5 + (Parcel.spawn w p k V f).cost)
  | .second _ k r U _ =>
    (returned s r).join (.idle X (localOps 15 3 14 + callWith 2 + callWith 4 +
      (Parcel.together w.H U V k).cost))

theorem ascend (w : Zone I X K) (u : Locker q I K) (cold : X → Option I)
    (ps : List (Option I)) (p : I → I) (V : Finset I) (l : Trail I X K) :
    Posts (ascent s w p V l) u (Parcel.ascend w u cold ps p V l) := by
  cases l with
  | stop | first => exact Batch.billed_idle ..
  | second f k r U h =>
    exact (refund s u r).post _ rfl (by simp only [Parcel.ascend];omega)
end Lock

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Direct.Refund
