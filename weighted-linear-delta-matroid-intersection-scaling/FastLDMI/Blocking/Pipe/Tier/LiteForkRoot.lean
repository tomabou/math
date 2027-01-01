import FastLDMI.Blocking.Pipe.Tier.LiteResidue

/-! The top fork stores the pivot choice, loan and residual pointer in the replay record while installing the same handle in the active table. -/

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


def rootFork (b : Stage w rq) (u : Locker rq I K) (cold : X → Option I)
    (p : I → I) (j : (Packet I X K)) (tr : (Trail I X K)) (k : I) : Result (Parcel rq I K) :=
  let r := b.residual j.x j.y k
  let y := Stage.fee j.x j.y k
  let e := u.spare.headD j.a
  let a := if j.y k = 0 then j.b else j.a
  let z := u.place e u.spare.tail r.value false
  let l := Mini.enter w.H p r.value k
  let t := Duty.mk p (.inner l.value e) (.first (.root j) k (some (e,a)) tr)
  let m := ForkData.mk k .top (some (e,a)) r.value
  ⟨⟨.start t,z.value,warm cold e,[],[.split m],spend w.flag y⟩,
    localOps 28 7 7+3*directRow+5*formNode 5+push1+3*callWith 5+
    r.cost+z.cost+l.cost+store1⟩

theorem rootFork_cost (b : Stage w rq) (u : Locker rq I K) (cold : X → Option I)
    (p : I → I) (j : (Packet I X K)) (tr : (Trail I X K)) (k : I) :
    Fast (rootFork b u cold p j tr k) := by
  have r := b.residual_cost j.x j.y k
  have v := u.place_cost (u.spare.headD j.a) u.spare.tail (b.residual j.x j.y k).value false
  have t := Mini.enter_cost w.H p (b.residual j.x j.y k).value k
  have s := b.small
  simp only [Fast,rootFork,localOps,directRow]
  scalar_charges

theorem rootFork_ok (b : Stage w rq) (h : l₁.Stores M)
    (g : Scheme w.T w.H φ w.matrix) (n : k ∈ w.H) (cold : X → Option I) (ps : (List (Option I)))
    (j : (Packet I X K)) (tr : TrailB I X K) :
    Responds w cold ps (.branch ⟨φ,.root j,tr⟩ M k)
      (rootFork b l₁ cold (view w.H φ) j (Trail.pack w.H tr) k).value := by
  have d : (Mini.enter w.H (view w.H φ) (Lane.residue j.x j.y k) k).value =
      Mini.store w.H id (Lane.start w.T φ j.x j.y k) := Mini.enter_ok g n id j.x j.y
  simp only [rootFork,h.spare,b.residual_ok,d]
  exact ⟨_,rfl,⟨rfl,h.place _ _ _ false,rfl,rfl,rfl⟩⟩


end Parcel

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

