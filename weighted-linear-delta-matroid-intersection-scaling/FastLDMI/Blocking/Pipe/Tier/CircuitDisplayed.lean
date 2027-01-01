import FastLDMI.Blocking.Pipe.Tier.CircuitMark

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

variable {α β γ : Panel I}


/-- An outgoing loss is already grouped. Padding entries, including
those in the source queue, have the empty neighborhood. -/
structure Display (α : Panel I) (A : I → I → K) (S L : Finset I) (φ : I → I)
    (T : Finset I) (x : Ack I K) (y : Reply I K) : Prop where
  echo : Echo (α.frame S L φ T) α.pad x y
  known : ∀ U, y = .loss U → U = ∅ ∨ ∃ v, Dye A S L U v
  fixed : ∀ U, y = .loss U → ∀ χ, (α.frame S L φ T).allow χ → SameClass χ U

theorem Display.move (h : Display α A S L φ T rx ry) (g : α.Moves β) (t : T ⊆ U) :
    Display β A S L φ U rx ry :=
  ⟨Panel.Echo.move h.echo g t,h.known,fun _ e _ a => h.fixed _ e _ ⟨a.1,g.keep _ a.2⟩⟩

theorem Display.zero (α : Panel I) (A : I → I → K) (S L : Finset I) (φ : I → I)
    (T : Finset I) : Display α A S L φ T (.loss 0) (.loss ∅) := by
  refine ⟨.loss (.zero ..),?_,?_⟩
  · intro U e;cases e;exact .inl rfl
  intro U e;cases e;simp [SameClass]

theorem Display.win {x : LayoutPlan I K} {y : Plan I K}
    (h : Layout (α.frame S L φ T) α.pad x y) : Display α A S L φ T (.win x) (.win y) :=
  ⟨.win h,fun _ e => (nomatch e),fun _ e => nomatch e⟩

abbrev Sent (α : Panel I) (A : I → I → K) (S L : Finset I) (φ : I → I) (T : Finset I) :=
  List.Forall₂ (Display α A S L φ T)

theorem aligned (h : Sent α A S L φ T xx rs) :
    Align (α.frame S L φ T) α.pad xx rs :=
  h.imp fun _ _ v => v.echo

theorem sent_move (h : Sent α A S L φ T xx rs) (g : α.Moves β) (t : T ⊆ U) :
    Sent β A S L φ U xx rs :=
  h.imp fun _ _ v => v.move g t


end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire
