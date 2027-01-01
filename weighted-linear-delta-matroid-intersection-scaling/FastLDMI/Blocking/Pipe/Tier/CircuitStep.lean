import FastLDMI.Blocking.Pipe.Tier.CircuitStage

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

variable [Fintype I]

variable {st : Stage q I K} {val : RecordState I X K}
    {ps : List (PacketLog I X K)} {qs : List (Turn I X K)}


theorem Live.step {x : Turn I X K} {y : PacketLog I X K}
    (h : Live st A S L H φ val) (a : Guide A S L) (b : Prefix A S L H)
    (t : Turns (α.frame S L φ (H \ S)) α.pad x y) (g : α.Moves st.view)
    (f : Inside (H \ S) y.strokes)
    (m : ∀ U, (y.eval A (H \ S) H ord val).2 = .loss U → ∃ v, Dye A S H U v) :
    Step A S L H φ st (y.eval A (H \ S) H ord val)
      (stage A H ord x st) (128*y.strokes.length + 1) := by
  have z := t.run A H ord (g.frame Subset.rfl) h.admits f h.stores g.ext
  obtain ⟨l,k,u⟩ := h.after (y:=y.eval A (H \ S) H ord val) a b z m
    (repainted y A (H \ S) H ord val.1 val.2)
  refine ⟨l,k,u,?_,?_⟩
  · apply (Panel.note_size (st.view.grow (x.run A H ord st.table).value.1.pad)
      (x.run A H ord st.table).value.2).trans
    have r := z.growth
    simp only [Panel.size,Panel.grow,Stage.view]
    omega
  have r := z.time
  have v : fields 2 + callWith 5 + fields 2 + readNode 1 + push1 + formNode 2 +
      produce 2 ≤ rate q := by unfold rate;scalar_charges
  simp only [stage,add_mul,one_mul]
  omega

/-- At each call we allocate the outgoing list node on return. The
sequence of recorded loss references is threaded in reverse order. -/
def batch (A : I → I → K) (H : Finset I) (ord : I → X) :
    List (Turn I X K) → Stage q I K → Result (Panel I × List (Ack I K))
  | [],s =>
    ⟨(s.view,[]),test1 + fields 3 + formNode 2 + formNode 0 + produce 2⟩
  | x::xs,s =>
    let u := stage A H ord x s
    let v := batch A H ord xs u.value.1
    ⟨(v.value.1,u.value.2::v.value.2),
      readNode 2 + callWith 5 + u.cost + fields 2 + callWith 5 + v.cost +
      fields 2 + push1 + produce 2⟩

structure Issued (A : I → I → K) (S L : Finset I) (φ : I → I) (T : Finset I)
    (α : Panel I) (rs : List (Reply I K)) (z : Result (Panel I × List (Ack I K)))
    (n time : ℕ) : Prop where
  ok : z.value.1.Ok A S L φ
  move : α.Moves z.value.1
  sent : Sent z.value.1 A S L φ T z.value.2 rs
  growth : z.value.1.size ≤ α.size + n
  cost : z.cost ≤ time


end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire
