import FastLDMI.Blocking.Pipe.Tier.LiteCacheWalk

/-! The bottom comparison: one orientation read, or an immediately resident row written just before the comparison. -/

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

def peekRow (s : Domain I) (m : Inbox I K) (u : Locker q I K)
    (c : X → Option I) (a : X) := openRow (cacheImage s m) (c a) (u.val a)

theorem peek_ok (s : Layout I q) (h : holds s A m₀ C)
    (r : Draw A C l₀.val cold a) :
    peekRow s.area m₀ (masked cold l₀) cold a = l₀.val a :=
  reheated s h r

def residentLow (s : Stage w rq) (m : Inbox I K) (u : Locker rq I K)
    (p : (Duty I X K)) (c : X → Option I) : Result (Parcel rq I K) :=
  match p.scene with
  | .root j =>
    let x := peekRow s.area m u c j.a
    let t := lastPair w.plan.row w.H x x
    let r := if t.value = none then Gear.flat p j.b j.a else Gear.flat p j.a j.b
    ⟨⟨r,u,c,[],[.wipe none],pause⟩,callWith 4+t.cost+localOps 12 3 14+push1⟩
  | .inner l a => Parcel.low s u p c l a

theorem pack_low (s : Stage w rq) (u : Locker rq I K) (p : (Duty I X K)) (l : Mini I K)
    (a : X) (c : X → Option I) (ps : (List (Option I))) :
    Parcel.low s (masked c u) p c l a = pack c ps (Parcel.low s u p c l a) := by
  have e : (masked c u).spare = u.spare := rfl
  simp only [Parcel.low,e,masked_place,Parcel.orient]
  split
  · rfl
  simp only [masked_val,warm,Function.update_self,opaqueRow]
  split <;> rfl

theorem pack_bottom (s : Stage w rq) (c : X → Option I) (ps : (List (Option I)))
    (u : Locker rq I K) (p : (Duty I X K)) (v : holds s.toLayout w.matrix m₀ C)
    (h : Draw w.matrix C u.val c p.scene.left) :
    residentLow s m₀ (masked c u) p c =
      pack c ps (Parcel.bottom s u p c) := by
  rcases p with ⟨z,f,t⟩
  cases f with
  | root j =>
    simp only [residentLow,Parcel.bottom,Parcel.orient,peek_ok s.toLayout v
      (show Draw w.matrix C u.val c j.a from h)]
    split <;> rfl
  | inner l a => exact pack_low s u _ l a c ps


end Station

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

