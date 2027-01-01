import FastLDMI.Blocking.Pipe.Tier.LitePop

/-! DFS work. The current page comes from the handle or from a cold diagonal lookup. Selection of a fresh slot leaves its full value as a pointer and posts the corresponding request. -/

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


def deck (c : Machine I X) (u : Locker q I K) (e : X) : Deck I X :=
  ⟨c.row,c.slot,c.H,c.base,c.ord,u.listed,e⟩

theorem seek_eq (h : l₀.Stores M) (c : Machine I X) (x : I → K) (e : X) :
    (seek (deck c l₀ e) l₀.index x).value = (c.deck M e).scan M.book x := by
  simp only [seek_ok,Deck.scan,Deck.missing,Locker.index,h.key,deck,Machine.deck]

def walkTime :=
  localOps 24 8 8+formNode 10+formNode 6+2*formNode 5+2*push1+2*callWith 3

def walk (w : Zone I X K) (u : Locker q I K) (p : (Duty I X K))
    (cold : X → Option I) (ps : (List (Option I))) (sk : Bool) (e : X)
    (a : Option X) (x : I → K) (h : (Hook I X K)) : Result (Parcel q I K) :=
  let y := weak w.plan w.matrix x (ps.headD none)
  let s := seek (deck w.plan u e) u.index y
  match s.value with
  | none =>
    let v := u.bump
    let z := Mail.mk u.child a e x (u.val e)
    ⟨⟨.pop p sk e h,v.value,cold,ps.tail,[.descend e none],⟨some z,none,false⟩⟩,
      walkTime+s.cost+callWith 1+v.cost⟩
  | some i =>
    let k := w.plan.base i
    let b := w.plan.ord k
    let t := u.proxy b
    let left := t.value.getD b
    let g := Gear.walk p sk e t.value (u.val left) (.resume left a x h)
    ⟨⟨g,u,cold,cold left::ps,[.descend e (some (i,left))],⟨none,some k,false⟩⟩,
      walkTime+s.cost+callWith 2+t.cost+localOps 10 1 4⟩

theorem walk_cost (b : Stage w rq) (u : Locker rq I K) (p : (Duty I X K))
    (cold : X → Option I) (ps : (List (Option I))) (sk : Bool) (e : X)
    (a : Option X) (x : I → K) (h : (Hook I X K)) :
    Fast (walk w u p cold ps sk e a x h) := by
  have n := b.small
  have t : (seek (deck w.plan u e) u.index
      (weak w.plan w.matrix x (ps.headD none))).cost ≤ 100*(w.H.card+1) := seek_cost ..
  apply Fast.short
  simp only [walk,walkTime,localOps]
  split
  · have := u.bump_cost;scalar_charges
  next i _ =>
    have := u.proxy_cost (w.plan.ord (w.plan.base i))
    scalar_charges


end Parcel

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

