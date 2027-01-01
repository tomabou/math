import FastLDMI.Blocking.Pipe.Tier.CircuitSides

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


def leftPair (kind : ForkKind) (ij : ℕ × ℕ) (n : ℕ) : ℕ × ℕ :=
  match kind with
  | .stay true => (n,ij.2)
  | .stay false => (ij.2,n)
  | _ => (0,n)

def rightPair (kind : ForkKind) (ij : ℕ × ℕ) (n : ℕ) : ℕ × ℕ :=
  match kind with
  | .top => (0,n)
  | .stay _ => (ij.1,n)
  | .mix => (ij.2,n)

theorem Pair.leftPair (h : Pair R p ij uv) (f : ForkData I X K)
    (m : Mask R p n (fiber R.vertices ψ f.k)) :
    Pair R p (Wire.leftPair f.kind ij n) (f.first R.vertices ψ uv) := by
  unfold Wire.leftPair ForkData.first
  cases f.kind with
  | stay k =>
    cases k
    · exact ⟨h.right,m⟩
    exact ⟨m,h.right⟩
  | top | mix => exact ⟨.zero ..,m⟩

theorem Pair.rightPair (h : Pair R p ij uv) (f : ForkData I X K) (m : Mask R p n U) :
    Pair R p (Wire.rightPair f.kind ij n) (f.second uv U) := by
  unfold Wire.rightPair ForkData.second
  cases f.kind with
  | stay => exact ⟨h.left,m⟩
  | top => exact ⟨.zero ..,m⟩
  | mix => exact ⟨h.right,m⟩

def lift (A : I → I → K) (L : Finset I) (i : I) (n : ℕ) (v : Ack I K) :
    AnswerOp q I K :=
  fun s => dispatch (match v with
    | .loss m => done (.loss m) s
    | .win u => done (.win (.add i (.put n L (A i) u))) s)

theorem Stores.lift (h : Stores R s b₀) (A : I → I → K) (L : Finset I) (f : ForkData I X K)
    (u : Mask R s.pad n (fiber R.vertices ψ f.k)) (e₀ : Echo R s.pad rx ry) :
    Run R s (f.lift A R.vertices L ψ (b₀,ry)).1
      (isAck (f.lift A R.vertices L ψ (b₀,ry)).2 R)
      (Wire.lift A L f.k n rx s) 2 := by
  cases e₀ with
  | loss g => exact (h.done (P:=isAck _ R) (Echo.loss g)).dispatch
  | win g =>
    simp only [Wire.lift,ForkData.lift]
    exact (h.done (P:=isAck _ R) (Echo.win (.add (.put u g)))).dispatch

def Ack.idLoss : Ack I K → ℕ
  | .loss n => n
  | .win _ => 0

def trueLoss : Reply I K → Finset I
  | .loss W => W
  | .win _ => ∅

theorem Echo.idLoss (e : Echo R p rx ry) : Mask R p rx.idLoss (trueLoss ry) := by
  cases e with
  | loss h => exact h
  | win => exact .zero ..


end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire
