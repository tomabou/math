import FastLDMI.Blocking.Pipe.Tier.CircuitUnwind

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
noncomputable section
set_option synthInstance.maxSize 1800

variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V W : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i j k : I} {a b e : X} {x y : I → K} {φ ψ χ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X} {c : Machine I X}
    {m n t u v l r : ℕ}

variable {p p' p'' : Pad I} {R R' R'' : Frame I}

variable {q : Room d} {s : Table q I K} {b₀ b₁ : Memo X I K}
    {Y G : Type} {P : Pad I → Y → Prop} {Q : Pad I → G → Prop}
    {z : Result (Table q I K × Y)}

variable [Fintype X]

variable {xx yy : List (Ack I K)} {rs rt : List (Reply I K)}
    {ord : I → X} {rx : Ack I K} {ry : Reply I K}
    {π : Option (Plan I K)} {τ : Option (LayoutPlan I K)}
    {f : ForkData I X K} {w : Option (X × (I → K))}

variable {ij : ℕ × ℕ} {uv : Sides I}


/-- The subcalls consume disjoint intervals. The validity judgment
determines whether to read a second child using the first return tag. -/
def Fight.run (A : I → I → K) (L : Finset I) (ord : I → X) :
    Fight I X K → ℕ × ℕ → AnswerOp q I K
  | .same a b,ij,s =>
    parseNode (chain (answer b none s) (lock a b ij))
  | .proxy a b u v i j d,ij,s =>
    parseNode (chain
      (chain (d.relay L ord u v i j s) (answer b)) (lock a b ij))
  | .empty a b,ij,s =>
    parseNode (chain (done (.loss ij.2) s) (lock a b ij))
  | .flat a b w z,ij,s =>
    parseNode (chain
      (chain (fresh w s) fun _ s =>
       chain (z.run L ord s) fun o s =>
       chain (answer b o s) (ifErase w.isSome ij.2))
      (lock a b ij))
  | .early a b f d,ij,s =>
    parseNode (chain
      (chain (load f s) fun _ s =>
       chain (emit f.k s) fun n s =>
       chain (d.run A L ord (leftPair f.kind ij n) s)
         (lift A L f.k n))
      (lock a b ij))
  | .again a b f d c,ij,s =>
    parseNode (chain
      (chain (load f s) fun _ s =>
       chain (emit f.k s) fun n s =>
       chain (d.run A L ord (leftPair f.kind ij n) s) fun r s =>
       chain (c.run A L ord (rightPair f.kind ij r.idLoss) s)
         (unwind L f ij r.idLoss))
      (lock a b ij))

abbrev Returns (R : Frame I) (s : Table q I K) (y : Choice I X K)
    (z : Result (Table q I K × Ack I K)) (n : ℕ) :=
  Run R s y.1 (isAck y.2 R) z n

theorem sealed {z : Result (Table q I K × Ack I K)} {y : Choice I X K}
    (h : Returns R s y z t) (g : R.Admits ψ) (a b : X)
    (u : Pair R s.pad ij uv) :
    Returns R s (Choice.seal R.vertices ψ a b uv y)
      (parseNode (chain z (lock a b ij))) (t+21) := h.seal g a b u

def Inside (T : Finset I) (st : List (Stroke I X K)) :=
  ∀ f, Stroke.split f ∈ st → f.k ∈ T

theorem Inside.tail {a : Stroke I X K} {st : List (Stroke I X K)} (h : Inside T (a::st)) :
    Inside T st := fun f e => h f (.tail _ e)

theorem Inside.split {st : List (Stroke I X K)} (h : Inside T (.split f::st)) : f.k ∈ T :=
  h _ (.head _)

theorem Inside.left {x y : List (Stroke I X K)} (h : Inside T (x ++ y)) : Inside T x :=
  fun f e => h f (List.mem_append_left _ e)

theorem Inside.right {x y : List (Stroke I X K)} (h : Inside T (x ++ y)) : Inside T y :=
  fun f e => h f (List.mem_append_right _ e)


end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire
