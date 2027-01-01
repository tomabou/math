import FastLDMI.Blocking.Pipe.Tier.LitePartners

/-! The physical front stack carries a row slice per argument and two local tags per lane. Gate operations use a single private registry. -/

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
    {h₀ : ContextA I K} {s₀ : Front I X K} {tk : Chit I X K}
local notation "Pk" => Packet I X K
local notation "Sh" => Shipment I X K
local notation "Fr" => Front I X K

inductive Coils (I K : Type)
  | stop
  | root (x y : I → K) (k : I)
  | left (b : Mini I K) (k : I) (h : Coils I K)
  | right (b : Mini I K) (h : Coils I K)

inductive Cue (I X K : Type)
  | idle
  | notify (j : Packet I X K)
  | root (x y : I → K)
  | look (l : Mini I K) (h : Coils I K)
  | back (u : Tag I) (h : Coils I K)

structure Sensor {X : Type} [LinearOrder X] {d : Arms.Dag.Order X}
    (q : Room d) (I K : Type) where
  color : I → I
  gate : Registry q
  task : Cue I X K

namespace Sensor

def enclose (H : Finset I) : ContextA I K → Coils I K
  | .stop => .stop
  | .root x y k => .root (slice H x) (slice H y) k
  | .left l k h => .left (Mini.store H (slice H) l) k (enclose H h)
  | .right l h => .right (Mini.store H (slice H) l) (enclose H h)

def key : Fr → X → X
  | .idle _ z | .notify _ z _ | .root _ z _ _ | .look _ z _ _ | .back _ z _ _ => z

def encode (H : Finset I) (a : Registry q) : Fr → Sensor q I K
  | .idle φ _ => ⟨view H φ,a,.idle⟩
  | .notify φ _ j => ⟨view H φ,a,.notify j⟩
  | .root φ _ x y => ⟨view H φ,a,.root (slice H x) (slice H y)⟩
  | .look φ _ l h => ⟨view H φ,a,.look (Mini.store H (slice H) l) (enclose H h)⟩
  | .back φ _ u h => ⟨view H φ,a,.back (Tag.project H u) (enclose H h)⟩

def Coupled (w : Zone I X K) (q : Room w.plan.slot) (s : Fr) (u : Sensor q I K) :=
  Accurate w.T w.H w.matrix s ∧ ∃ a : Registry q, a.key = key s ∧ u = encode w.H a s

def start (q : Room d) (H : Finset I) (φ : I → I) (K : Type) :
    Result (Sensor q I K) :=
  let z := Registry.create q id ∅
  ⟨⟨view H φ,z.value,.idle⟩,callWith 3+z.cost+localOps 4 0 4+
    H.card*(readNode 2+fetch1+store1+test1+pass1)⟩

theorem initial (h : Scheme w.T w.H w.plan.base w.matrix) (rq : Room w.plan.slot) :
    Coupled w rq (frontStart w.plan) (start rq w.H w.plan.base K).value :=
  ⟨h,_,(Registry.create_ok rq id ∅).1,rfl⟩

theorem start_cost (q : Room d) (H : Finset I) (φ : I → I) (K : Type) :
    (start q H φ K).cost ≤ 240*(d.axis.len+H.card+1) := by
  have t := (Registry.create_ok q id ∅).2.2.2
  simp only [start,localOps]
  scalar_charges

end Sensor

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

