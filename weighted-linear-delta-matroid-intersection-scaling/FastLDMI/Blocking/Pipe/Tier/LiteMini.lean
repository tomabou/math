import FastLDMI.Blocking.Pipe.Tier.LiteLayout

/-! The physical lane carries two tags and a row handle. A local handle exposes just its page. The numerical desk instead has access to the entire row. -/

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

structure Mini (I K : Type) where
  left : Tag I
  x : I → K
  right : Tag I
  j : I

namespace Mini
variable {sl : Lane I K} {ρ : (I → K) → I → K} {b₀ : Mini I K}

def store (H : Finset I) (ρ : (I → K) → I → K) (sl : Lane I K) : Mini I K :=
  ⟨Tag.project H sl.l,ρ sl.x,Tag.project H sl.r,sl.j⟩

def seats (H : Finset I) (b : Mini I K) := Tag.union H b.left b.right

theorem seats_ok (H : Finset I) (ρ : (I → K) → I → K) (sl : Lane I K) :
    (seats H (store H ρ sl)).value = Tag.project H sl.Seats :=
  Tag.union_ok .. 

theorem seats_cost (H : Finset I) (b : Mini I K) :
    (seats H b).cost ≤ 32*(H.card+1) := Tag.union_cost .. 

def enter (H : Finset I) (p : I → I) (z : I → K) (k : I) : Result (Mini I K) :=
  let g := Tag.group H p k
  ⟨⟨Tag.vacant I,z,g.value,p k⟩,callWith 3+g.cost+fetch1+fetch1+localOps 3 0 4⟩

theorem enter_ok (g : Scheme T H φ A) (m : k ∈ H) (ρ : (I → K) → I → K)
    (x y : I → K) :
    (enter H (view H φ) (ρ (Lane.residue x y k)) k).value =
      store H ρ (Lane.start T φ x y k) := by
  simp only [enter,store,Lane.start,Tag.group_ok g m,visible m,Tag.empty_ok];rfl

theorem enter_cost (H : Finset I) (p : I → I) (z : I → K) (k : I) :
    (enter H p z k).cost ≤ 64*(H.card+1) := by
  have := Tag.group_cost H p k
  simp only [enter,localOps]
  scalar_charges

def next (x y : I → K) (k : I) (u : Tag I) : Result (Mini I K) :=
  ⟨⟨Tag.vacant I,Lane.pivoting x y k,u,u.low.getD k⟩,
    localOps 5 2 4+directRow+fetch1⟩

theorem next_ok (H : Finset I) (ρ : (I → K) → I → K)
    (e : ρ y k = y k) (x : I → K) (U : Finset I) :
    (next (ρ x) (ρ y) k (Tag.project H U)).value =
      store H ρ (Lane.follow U x y k) := by
  simp only [next,store,Lane.follow,Lane.pivoting,e,Tag.empty_ok,Tag.pin_ok]
  split <;> rfl

theorem next_cost (x y : I → K) (k : I) (u : Tag I) :
    (next x y k u).cost ≤ 40 := by
  simp only [next,localOps,directRow]
  decide

end Mini

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

