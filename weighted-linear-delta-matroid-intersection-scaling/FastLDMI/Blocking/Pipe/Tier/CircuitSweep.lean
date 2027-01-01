import FastLDMI.Blocking.Pipe.Tier.CircuitScan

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

variable {w₀ : Zone I X K} {hs : List (Finset I)} {zs : List (Slip I X K)}
    {D : Type} {bs : List (Bid D I K)} {resolution : Resolution D I K}
    {strip : Compact I X K}


/-- Sweep only the selected plan. Intermediate plans may share tails.
The pass adds exactly the references used by put nodes. -/
def sweep : LayoutPlan I K → List ℕ → Result (List ℕ)
  | .base ..,js => ⟨js,test1+produce 1⟩
  | .add _ x,js =>
    let z := sweep x js
    ⟨z.value,readNode 2 + callWith 2 + z.cost + produce 1⟩
  | .put n _ _ x,js =>
    let z := sweep x (n::js)
    ⟨z.value,readNode 4 + push1 + callWith 2 + z.cost + produce 1⟩

theorem sweep_cost (x : LayoutPlan I K) (js : List ℕ) :
    (sweep x js).value.length ≤ js.length + x.words ∧ (sweep x js).cost ≤ 100*x.words := by
  induction x generalizing js with
  | base => simp only [sweep,LayoutPlan.words];exact ⟨by omega,by scalar_charges⟩
  | add i x ih =>
    obtain ⟨m,t⟩ := ih js
    simp only [sweep,LayoutPlan.words]
    exact ⟨by omega,by scalar_charges⟩
  | put n H x y ih =>
    obtain ⟨m,t⟩ := ih (n::js)
    rw [List.length_cons] at m
    simp only [sweep,LayoutPlan.words]
    exact ⟨by omega,by scalar_charges⟩

def Panel.trace (α : Panel I) (x : LayoutPlan I K) : Panel I :=
  ⟨α.pad,(sweep x α.refs).value⟩

theorem trace_ok {x : LayoutPlan I K} {y : Plan I K}
    (t : Layout (α.frame S L φ (L \ S)) α.pad x y)
    (v : Pipe.Fits A S L y) (h : α.Ok A S L φ) :
    α.Moves (α.trace x) ∧ (α.trace x).Ok A S L φ ∧
    ∀ χ, ((α.trace x).frame S L φ (L \ S)).allow χ →
      LayoutPlan.Agrees α.pad.board (L \ S) χ x y := by
  induction v generalizing α x with
  | base =>
    cases t
    exact ⟨.refl _,h,fun _ _ => .base ..⟩
  | add _ _ ih =>
    cases t with
    | add u =>
      obtain ⟨e,k,b⟩ := ih u h
      exact ⟨e,k,fun χ g => .add (b χ g)⟩
  | @put U H z w y v _ _ ih =>
    cases t with
    | @put n _ _ _ a _ m u =>
      have r := α.move_mark n
      obtain ⟨e,k,b⟩ := ih (α:=α.mark n) (u.later (r.frame Subset.rfl)) (h.mark m v)
      refine ⟨r.trans e,k,?_⟩
      intro χ g
      have f : ((α.mark n).frame S L φ (L \ S)).allow χ := ⟨g.1,e.keep _ g.2⟩
      exact .put (m.part.trans v.sub) (m.accurate _ ⟨f.1,r.keep _ f.2⟩)
        (Panel.marked m f) (b χ g)


end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire
