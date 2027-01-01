import FastLDMI.Blocking.Pipe.Tier.CircuitBatch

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


/-- Only base witnesses are produced at the source layer. -/
def seed : Reply I K → Result (Ack I K)
  | .win (.base i j) =>
    ⟨.win (.base i j),readNode 1 + readNode 2 + formNode 2 + formNode 1 + produce 1⟩
  | _ => ⟨.loss 0,readNode 1 + readNode 2 + formNode 1 + produce 1⟩

def bottom : List (Reply I K) → Result (List (Ack I K))
  | [] => ⟨[],test1+formNode 0+produce 1⟩
  | r::rs =>
    let a := seed r
    let b := bottom rs
    ⟨a.value::b.value,readNode 2 + callWith 1 + a.cost + callWith 1 + b.cost + push1 + produce 1⟩

theorem seed_ok (v : seedAnswer ry) :
    Display α A S L φ T (seed ry).value ry ∧ (seed ry).cost ≤ 100 := by
  cases ry with
  | loss U =>
    change U = ∅ at v
    subst U
    exact ⟨.zero ..,by simp only [seed];scalar_charges⟩
  | win q =>
    cases q with
    | base i j => exact ⟨.win (.base i j),by simp only [seed];scalar_charges⟩
    | add | put => exact False.elim v

theorem bottom_ok (v : ∀ r ∈ rs, seedAnswer r) :
    Sent α A S L φ T (bottom rs).value rs ∧ (bottom rs).cost ≤ 200*(rs.length+1) := by
  induction rs with
  | nil => exact ⟨.nil,by simp only [bottom,List.length_nil];scalar_charges⟩
  | cons r rs ih =>
    obtain ⟨x,y⟩ := List.forall_mem_cons.mp v
    obtain ⟨h,t⟩ := ih y
    have j := seed_ok (α:=α) (A:=A) (S:=S) (L:=L) (φ:=φ) (T:=T) x
    refine ⟨.cons j.1 h,?_⟩
    have l := j.2
    simp only [bottom,List.length_cons]
    scalar_charges


end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire
