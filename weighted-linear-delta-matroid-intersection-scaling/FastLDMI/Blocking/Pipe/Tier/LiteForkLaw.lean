import FastLDMI.Blocking.Pipe.Tier.LiteForkSide

/-! Fork synchronization includes metadata, charges, value registration and the precise stroke. -/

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


theorem sideFork_ok (b : Stage w rq) (h : l₁.Stores M)
    (g : Scheme w.T w.H φ w.matrix) (n : k ∈ w.H) (z : sl.r ⊆ w.H)
    (cold : X → Option I) (ps : (List (Option I))) (a : X) (tr : TrailB I X K) :
    Responds w cold ps (.branch ⟨φ,.inner sl a,tr⟩ M k)
      (sideFork b l₁ cold (view w.H φ) (Mini.store w.H id sl) a (Trail.pack w.H tr) k).value := by
  have d : (Mini.first w.H w.paid (view w.H φ) (Mini.store w.H id sl) k
      (Lane.residue sl.screen (w.paid sl.j) k)).value =
      Mini.store w.H id (Lane.first w.T φ w.paid sl k) :=
    Mini.first_ok g n id w.paid (fun _ => rfl) (fun e => later_ok e _)
  have i : (Mini.store w.H id sl).j = sl.j := rfl
  simp only [sideFork,h.spare,i,screen_ok b z,b.residual_ok,d,visible n,
    Responds,rawNext,rawKeys,paidStroke,giveOut,splitOut,sideData,branchBits,
    branchB,Face.job,Job.first,Job.load,loanB,Job.peer]
  split
  · exact ⟨_,rfl,⟨rfl,h,rfl,rfl,rfl⟩⟩
  next e =>
    simp only [later_ok e]
    exact ⟨_,rfl,⟨rfl,h.place _ _ _ false,rfl,rfl,rfl⟩⟩

def branch (b : Stage w rq) (u : Locker rq I K) (cold : X → Option I)
    (p : (Duty I X K)) (k : I) : Result (Parcel rq I K) :=
  let t := match p.scene with
    | .root j => rootFork b u cold p.color j p.stack k
    | .inner l a => sideFork b u cold p.color l a p.stack k
  t

theorem branch_cost (b : Stage w rq) (u : Locker rq I K) (cold : X → Option I)
    (p : (Duty I X K)) (k : I) : Fast (branch b u cold p k) := by
  unfold branch
  split
  · exact rootFork_cost ..
  exact sideFork_cost ..

theorem branch_ok (b : Stage w rq) (h : l₁.Stores M)
    (g : Scheme w.T w.H s₀.φ w.matrix) (n : k ∈ w.H) (z : Bounded w.H s₀.face)
    (cold : X → Option I) (ps : (List (Option I))) :
    Responds w cold ps (.branch s₀ M k)
      (branch b l₁ cold (Duty.pack w.H s₀) k).value := by
  rcases s₀ with ⟨p,f,tr⟩
  cases f with
  | root => exact rootFork_ok b h g n .. 
  | inner => exact sideFork_ok b h g n z ..


end Parcel

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

