import FastLDMI.Blocking.Pipe.Tier.CircuitTurn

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


structure Panel (I : Type) [LinearOrder I] where
  pad : Pad I
  refs : List ℕ

namespace Panel

def size (a : Panel I) := a.pad.next + a.refs.length

def start (I : Type) [LinearOrder I] : Panel I := ⟨Pad.beginPad I,[]⟩

def frame (a : Panel I) (S L : Finset I) (φ : I → I) (T : Finset I) : Frame I where
  vertices := T
  allow χ := Coarse (L \ S) φ χ ∧ Circuit.grouped a.pad.board a.refs χ

structure Moves (a b : Panel I) : Prop where
  ext : a.pad.Ext b.pad
  keep : ∀ χ, Circuit.grouped b.pad.board b.refs χ → Circuit.grouped a.pad.board a.refs χ

structure Ok (a : Panel I) (A : I → I → K) (S L : Finset I) (φ : I → I) : Prop where
  live : ∀ i ∈ a.refs, i < a.pad.next ∧ a.pad.image i ⊆ L \ S
  groups : ∃ us : List (Finset I),
    (∀ U ∈ us, ∃ p, Dye A S L U p) ∧
    ∀ χ : I → I, Coarse (L \ S) φ χ →
      (Circuit.grouped a.pad.board a.refs χ ↔ ∀ U ∈ us, SameClass χ U)

variable {a b c : Panel I}

theorem Moves.refl (a : Panel I) : a.Moves a := ⟨.refl _,fun _ h => h⟩

theorem Moves.trans (h : a.Moves b) (g : b.Moves c) : a.Moves c :=
  ⟨h.ext.trans g.ext,fun χ k => h.keep χ (g.keep χ k)⟩

theorem Moves.frame (h : a.Moves b) (k : T ⊆ U) :
    (a.frame S L φ T).Refines (b.frame S L φ U) :=
  ⟨k,fun v => ⟨v.1,h.keep _ v.2⟩⟩

theorem start_ok (A : I → I → K) (S L : Finset I) (φ : I → I) :
    (start I).Ok A S L φ := by
  exact ⟨by simp [start],[],by simp,by simp [start,Circuit.grouped]⟩

def grow (a : Panel I) (p : Pad I) : Panel I := ⟨p,a.refs⟩

theorem Ok.grow (h : a.Ok A S L φ) (e : a.pad.Ext p) :
    a.Moves (a.grow p) ∧ (a.grow p).Ok A S L φ := by
  have eq (χ : I → I) : Circuit.grouped p.board a.refs χ ↔
      Circuit.grouped a.pad.board a.refs χ := by
    unfold Circuit.grouped
    exact forall_congr' fun i => forall_congr' fun m =>
      iff_of_eq (congrArg (SameClass χ) (e.keeps (h.live i m).1))
  refine ⟨⟨e,fun χ => (eq χ).mp⟩,?_,?_⟩
  · intro i m
    obtain ⟨b,c⟩ := h.live _ m
    exact ⟨b.trans_le e.len,(e.keeps b).symm ▸ c⟩
  obtain ⟨us,g,t⟩ := h.groups
  exact ⟨us,g,fun χ u => (eq χ).trans (t χ u)⟩

end Panel


end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire
