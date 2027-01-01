import FastLDMI.Blocking.Pipe.Tier.LiteOpening

/-! Deferred class fusions are paid at the pop or confirmation that actually performs them. -/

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


def closed (j : (Duty I X K)) (sk : Bool) :=
  if sk then Gear.swallow j 0 ∅ else Gear.confirm j ∅

def pop (u : Locker q I K) (p : (Duty I X K)) (cold : X → Option I) (ps : (List (Option I)))
    (sk : Bool) (e : X) : (Hook I X K) → Result (Parcel q I K)
  | .stop =>
    ⟨⟨closed p sk,u,cold,ps,[],pause⟩,localOps 8 4 10⟩
  | .tie a b h =>
    let v := u.combine a b
    ⟨⟨.pop p sk e h,v.value,cold,ps,[],pause⟩,callWith 3+v.cost+localOps 14 4 12⟩
  | .resume a t x h =>
    let v := u.combine a e
    ⟨⟨.walk p sk e t x h,v.value,cold,ps,[],pause⟩,callWith 3+v.cost+localOps 15 4 14⟩

theorem pop_cost (u : Locker q I K) (p : (Duty I X K)) (cold : X → Option I) (ps : (List (Option I)))
    (sk : Bool) (e : X) (h : (Hook I X K)) :
    Fast (pop u p cold ps sk e h) := by
  have := q.one
  apply Fast.short
  cases h <;> simp only [pop,localOps]
  · scalar_charges
  next a b h => have := u.combine_cost a b;scalar_charges
  next a t x h => have := u.combine_cost a e;scalar_charges

theorem pop_ok (h : l₀.Stores M) (w : Zone I X K) (p : (TaskB I X K)) (cold : X → Option I)
    (ps : (List (Option I))) (sk : Bool) (e : X) (v : (Hook I X K)) :
    Responds w cold ps (.pop p M sk e v)
      (pop l₀ (Duty.pack w.H p) cold ps sk e v).value := by
  cases v with
  | stop => cases sk <;> exact ⟨_,rfl,⟨rfl,h,rfl,rfl,rfl⟩⟩
  | tie a b h₁ => exact ⟨_,rfl,⟨rfl,h.combine a b,rfl,rfl,rfl⟩⟩
  | resume a t x h₁ => exact ⟨_,rfl,⟨rfl,h.combine a e,rfl,rfl,rfl⟩⟩

def confirm (c : Machine I X) (u : Locker q I K) (p : (Duty I X K))
    (cold : X → Option I) (ps : (List (Option I))) (U : Finset I) : Result (Parcel q I K) :=
  let v := u.combine p.scene.left (p.scene.right c)
  ⟨⟨.back p.color p.stack U,v.value,cold,ps,[],pause⟩,callWith 3+v.cost+localOps 18 4 12⟩

theorem confirm_cost (c : Machine I X) (u : Locker q I K) (p : (Duty I X K))
    (cold : X → Option I) (ps : (List (Option I))) (U : Finset I) :
    Fast (confirm c u p cold ps U) := by
  have := q.one
  have := u.combine_cost p.scene.left (p.scene.right c)
  apply Fast.short
  simp only [confirm,localOps]
  scalar_charges

theorem confirm_ok (h : l₀.Stores M) (w : Zone I X K) (p : (TaskB I X K))
    (cold : X → Option I) (ps : (List (Option I))) (U : Finset I) :
    Responds w cold ps (.confirm p M U)
      (confirm w.plan l₀ (Duty.pack w.H p) cold ps U).value := by
  have i : (Duty.pack w.H p).scene.left = p.face.left := Scene.left_ok ..
  have j : (Duty.pack w.H p).scene.right w.plan = p.face.right w.plan := Scene.right_ok ..
  simp only [confirm,i,j]
  exact ⟨_,rfl,⟨rfl,h.combine _ _,rfl,rfl,rfl⟩⟩


end Parcel

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

