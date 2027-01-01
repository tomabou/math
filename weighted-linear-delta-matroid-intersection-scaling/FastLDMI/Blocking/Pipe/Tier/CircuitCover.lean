import FastLDMI.Blocking.Pipe.Tier.CircuitFlat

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


def tie (a b : X) (u : Ack I K) : AnswerOp q I K :=
  fun s => dispatch (match u with
    | .loss n => chain (link a b n s) fun _ s => done (.loss n) s
    | .win t => done (.win t) s)

theorem Stores.tie (h : Stores R s b₀) (a b : X) (e₀ : Echo R s.pad rx ry) :
    Run R s (Choice.attach a b (b₀,ry)).1 (isAck (Choice.attach a b (b₀,ry)).2 R)
      (Wire.tie a b rx s) 12 := by
  cases e₀ with
  | loss g =>
    simp only [Wire.tie,Choice.attach]
    refine Run.dispatch (n:=11) ?_
    refine (h.link a b g).chain (m:=1) ?_
    intro s₁ _ e₁ h₁ _
    exact h₁.done (.loss (g.grow e₁))
  | win g => exact (h.done (P:=isAck _ R) (Echo.win g)).dispatch.weaken (by decide)

def erase (n : ℕ) (u : Ack I K) : AnswerOp q I K :=
  fun s => dispatch (match u with
    | .loss m => chain (combine n m s) fun j s => done (.loss j) s
    | .win t => done (.win t) s)

theorem Stores.erase (h : Stores R s b₀) (u : Mask R s.pad n U)
    (e₀ : Echo R s.pad rx ry) :
    Run R s b₀ (isAck (unmask U ry) R) (Wire.erase n rx s) 4 := by
  cases e₀ with
  | loss g =>
    simp only [Wire.erase,unmask]
    refine Run.dispatch (n:=3) ?_
    refine (h.combine u g).chain (m:=1) ?_
    intro s₁ _ _ h₁ e
    exact h₁.done (.loss e)
  | win g => exact (h.done (P:=isAck _ R) (Echo.win g)).dispatch.weaken (by decide)

/-- Cluster closure requires no circuit node. Its image is preserved
by all the colors admitted in this frame. -/
def box (n m : ℕ) (u : Ack I K) : AnswerOp q I K :=
  fun s => dispatch (match u with
    | .loss k =>
      chain (combine n k s) fun i s =>
      chain (combine i m s) fun j s => done (.loss j) s
    | .win t => done (.win t) s)

theorem Stores.box (h : Stores R s b₀) (g : R.Admits ψ) (u : Mask R s.pad n U)
    (v : Mask R s.pad m V) (e₀ : Echo R s.pad rx ry) :
    Run R s b₀ (isAck (cover R.vertices ψ U V ry) R) (Wire.box n m rx s) 6 := by
  cases e₀ with
  | loss k =>
    simp only [Wire.box,cover]
    refine Run.dispatch (n:=5) ?_
    refine (h.combine u k).chain (m:=3) ?_
    intro s₁ _ e₁ h₁ e
    refine (h₁.combine e (v.grow e₁)).chain (m:=1) ?_
    intro s₂ _ _ h₂ i
    exact h₂.done (.loss (Mask.close i g))
  | win k => exact (h.done (P:=isAck _ R) (Echo.win k)).dispatch.weaken (by decide)


end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire
