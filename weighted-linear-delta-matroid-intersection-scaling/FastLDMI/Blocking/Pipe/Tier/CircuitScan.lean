import FastLDMI.Blocking.Pipe.Tier.CircuitMass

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


abbrev Pick (D I K : Type) := Option (Bid D I K × LayoutPlan I K)

def inspect : List (Bid D I K) → List (Ack I K) → Result (Pick D I K)
  | [],_ => ⟨none,test1+formNode 0+produce 1⟩
  | _::_,[] => ⟨none,2*test1+formNode 0+produce 1⟩
  | _::bs,.loss _::xs =>
    let y := inspect bs xs
    ⟨y.value,2*readNode 2 + test1 + callWith 2 + y.cost + produce 1⟩
  | b::_,.win p::_ =>
    ⟨some (b,p),2*readNode 2 + readNode 1 + formNode 2 + formNode 1 + produce 1⟩

theorem inspect_cost (bs : List (Bid D I K)) (xs : List (Ack I K)) :
    (inspect bs xs).cost ≤ 100*(xs.length+1) := by
  induction bs generalizing xs with
  | nil => simp only [inspect];scalar_charges
  | cons b bs ih =>
    cases xs with
    | nil => simp only [inspect];scalar_charges
    | cons r rs =>
      specialize ih rs
      cases r <;> simp only [inspect,List.length_cons] <;> scalar_charges

inductive Picked (R : Frame I) (p : Pad I) :
    Pick D I K → Option (Bid D I K × Plan I K) → Prop
  | none : Picked R p none none
  | some {b : Bid D I K} {x y} : Layout R p x y → Picked R p (some (b,x)) (some (b,y))

theorem inspect_ok (bs : List (Bid D I K)) (h : Sent α A S L φ (L \ S) xx rs)
    (a : Guide A S L) (b : Palette A S L ψ)
    (g : (α.frame S L φ (L \ S)).Admits ψ) :
    Picked (α.frame S L φ (L \ S)) α.pad (inspect bs xx).value
      (applyReplies (L \ S) ψ bs rs).selected ∧
    (α.frame S L φ (L \ S)).Admits (applyReplies (L \ S) ψ bs rs).colors := by
  induction bs generalizing xx rs ψ with
  | nil => exact ⟨.none,g⟩
  | cons i bs ih =>
    cases h with
    | nil => exact ⟨.none,g⟩
    | cons t v =>
      cases t.echo with
      | win y => exact ⟨.some y,g⟩
      | @loss n U y =>
        rw [inspect,applyReplies]
        rcases t.known _ rfl with rfl|⟨x,d⟩
        · rw [over_empty]
          exact ih v b g
        exact ih v (b.merge a d) (fun χ k => merged b (g χ k) d.sub (t.fixed _ rfl χ k))


end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire
