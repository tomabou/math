import FastLDMI.Blocking.Pipe.Tier.CircuitFork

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


def ifErase (flag : Bool) (n : ℕ) (u : Ack I K) : AnswerOp q I K :=
  fun s => dispatch (if flag then erase n u s else done u s)

theorem Stores.ifErase (h : Stores R s b₀) (flag : Bool) (u : Mask R s.pad n U)
    (e₀ : Echo R s.pad rx ry) :
    Run R s b₀ (isAck (if flag then unmask U ry else ry) R)
      (Wire.ifErase flag n rx s) 5 := by
  unfold Wire.ifErase
  refine Run.dispatch (n:=4) ?_
  split
  · exact h.erase u e₀
  exact (h.done (P:=isAck _ R) e₀).weaken (by decide)

def ifTie (loan : Option (X × X)) (u : Ack I K) : AnswerOp q I K :=
  fun s => dispatch (match loan with
    | none => done u s
    | some (a,b) => tie a b u s)

def repay (loan : Option (X × X)) (z : Choice I X K) : Choice I X K :=
  match loan with
  | none => z
  | some (a,b) => Choice.attach a b z

theorem Stores.ifTie (h : Stores R s b₀) (loan : Option (X × X))
    (e₀ : Echo R s.pad rx ry) :
    Run R s (repay loan (b₀,ry)).1 (isAck (repay loan (b₀,ry)).2 R)
      (Wire.ifTie loan rx s) 13 := by
  cases loan with
  | none => exact (h.done (P:=isAck _ R) e₀).dispatch.weaken (by decide)
  | some z => exact (h.tie z.1 z.2 e₀).dispatch

def cancel : ForkKind → Bool
  | .top => false
  | _ => true

def unwind (L : Finset I) (f : ForkData I X K) (ij : ℕ × ℕ) (n : ℕ)
    (u : Ack I K) : AnswerOp q I K := fun s =>
  chain (restore L n f.value u s) fun v s =>
  chain (ifErase (cancel f.kind) ij.2 v s) (ifTie f.loan)

theorem unwind_eq (L : Finset I) (f : ForkData I X K) (U : Finset I)
    (uv : Sides I) (ry : Reply I K) (b₀ : Memo X I K) :
    f.unwind L uv U (b₀,ry) =
    repay f.loan (b₀,if cancel f.kind then unmask uv.2 (revise L U f.value ry)
      else revise L U f.value ry) := by
  unfold ForkData.unwind repay
  cases f.kind <;> rfl

theorem Stores.unwind (h : Stores R s b₀) (L : Finset I) (f : ForkData I X K)
    (u : Pair R s.pad ij uv) (m : Mask R s.pad n U) (e₀ : Echo R s.pad rx ry) :
    Run R s (f.unwind L uv U (b₀,ry)).1 (isAck (f.unwind L uv U (b₀,ry)).2 R)
      (Wire.unwind L f ij n rx s) 24 := by
  rw [unwind_eq,Wire.unwind]
  refine (h.restore L f.value m e₀).chain (m:=19) ?_
  intro s₁ _ e₁ h₁ v
  refine (h₁.ifErase (cancel f.kind) (u.right.grow e₁) v).chain (m:=13) ?_
  intro s₂ _ _ h₂ w
  exact h₂.ifTie f.loan w


end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire
