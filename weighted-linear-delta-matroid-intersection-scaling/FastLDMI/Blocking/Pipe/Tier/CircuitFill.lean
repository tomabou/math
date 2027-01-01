import FastLDMI.Blocking.Pipe.Tier.CircuitSeed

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


def refill : List Bool → List (Ack I K) → Result (List (Ack I K))
  | [],_ => ⟨[],test1+formNode 0+produce 1⟩
  | false::ds,rs =>
    let v := refill ds rs
    ⟨.loss 0::v.value,readNode 2 + test1 + callWith 2 + v.cost + formNode 1 + push1 + produce 1⟩
  | true::ds,r::rs =>
    let v := refill ds rs
    ⟨r::v.value,readNode 2 + test1 + readNode 2 + callWith 2 + v.cost + push1 + produce 1⟩
  | true::_,[] => ⟨[],readNode 2+test1+test1+formNode 0+produce 1⟩

theorem refill_ok (ds : List Bool) (v : Sent α A S L φ T xx rs) :
    Sent α A S L φ T (refill ds xx).value (fill ds rs) ∧
      (refill ds xx).cost ≤ 100*(ds.length+1) ∧ (refill ds xx).value.length ≤ ds.length := by
  induction ds generalizing xx rs with
  | nil => exact ⟨.nil,by simp only [refill,List.length_nil];scalar_charges,le_rfl⟩
  | cons d ds ih =>
    cases d with
    | false =>
      obtain ⟨k,t,g⟩ := ih v
      refine ⟨.cons (.zero ..) k,?_,Nat.succ_le_succ g⟩
      simp only [refill,List.length_cons];scalar_charges
    | true =>
      cases v with
      | nil => exact ⟨.nil,by simp only [refill,List.length_cons];scalar_charges,Nat.zero_le _⟩
      | cons a h =>
        obtain ⟨k,t,g⟩ := ih h
        refine ⟨.cons a k,?_,Nat.succ_le_succ g⟩
        simp only [refill,List.length_cons];scalar_charges


end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire
