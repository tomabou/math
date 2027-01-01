import FastLDMI.Blocking.Pipe.Tier.CircuitCover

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


structure Pair (R : Frame I) (p : Pad I) (ij : ℕ × ℕ) (uv : Sides I) : Prop where
  left : Mask R p ij.1 uv.1
  right : Mask R p ij.2 uv.2

theorem Pair.grow (t : Pair R p ij uv) (e : p.Ext p') : Pair R p' ij uv :=
  ⟨t.left.grow e,t.right.grow e⟩

theorem Pair.zero (R : Frame I) (p : Pad I) : Pair R p (0,0) (∅,∅) :=
  ⟨.zero ..,.zero ..⟩

def lock (a b : X) (ij : ℕ × ℕ) (u : Ack I K) : AnswerOp q I K :=
  fun s => chain (box ij.1 ij.2 u s) (tie a b)

theorem Stores.seal (h : Stores R s b₀) (g : R.Admits ψ) (a b : X)
    (u : Pair R s.pad ij uv) (e₀ : Echo R s.pad rx ry) :
    Run R s (Choice.seal R.vertices ψ a b uv (b₀,ry)).1
      (isAck (Choice.seal R.vertices ψ a b uv (b₀,ry)).2 R)
      (Wire.lock a b ij rx s) 19 := by
  unfold Wire.lock Choice.seal
  refine (h.box g u.left u.right e₀).chain (m:=12) ?_
  intro s₁ _ _ h₁ e₁
  exact h₁.tie a b e₁

theorem Run.seal {z : Result (Table q I K × Ack I K)}
    (h : Run R s b₀ (isAck ry R) z t) (g : R.Admits ψ) (a b : X)
    (u : Pair R s.pad ij uv) :
    Run R s (Choice.seal R.vertices ψ a b uv (b₀,ry)).1
      (isAck (Choice.seal R.vertices ψ a b uv (b₀,ry)).2 R)
      (Wire.parseNode (Wire.chain z (Wire.lock a b ij))) (t+21) := by
  refine Run.parseNode (n:=t+1+19) ?_
  refine h.chain (m:=19) ?_
  intro s₁ _ e₁ h₁ e
  exact h₁.seal g a b (u.grow e₁) e

def restore (L : Finset I) (n : ℕ) (x : I → K) (u : Ack I K) : AnswerOp q I K :=
  fun s => dispatch (match u with
    | .loss m => chain (combine n m s) fun j s => done (.loss j) s
    | .win t => done (.win (.put n L x t)) s)

theorem Stores.restore (h : Stores R s b₀) (L : Finset I) (x : I → K)
    (u : Mask R s.pad n U) (e₀ : Echo R s.pad rx ry) :
    Run R s b₀ (isAck (revise L U x ry) R) (Wire.restore L n x rx s) 4 := by
  cases e₀ with
  | loss g =>
    simp only [Wire.restore,revise]
    refine Run.dispatch (n:=3) ?_
    refine (h.combine u g).chain (m:=1) ?_
    intro s₁ _ _ h₁ e
    exact h₁.done (.loss e)
  | win g =>
    exact (h.done (P:=isAck _ R) (Echo.win (.put u g))).dispatch.weaken (by decide)


end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire
