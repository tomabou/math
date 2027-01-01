import FastLDMI.Blocking.Pipe.Tier.CircuitRelay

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


def Plain.run (L : Finset I) (ord : I → X) : Plain I X K → Job q I K
  | .stop a b,s =>
    parseNode (chain (link a b 0 s) fun _ s => done none s)
  | .lift a b e x z d,s =>
    parseNode (chain (loaded b e x z s) fun _ s =>
      chain (d.submit L ord a e s) (join a b e))

theorem Flats.run {x : Plain I X K} {y : FlatLog I X K} (t : Flats R p x y)
    (L : Finset I) (ord : I → X) (g : R.Refines R') (h : Stores R' s b₀)
    (e : p.Ext s.pad) :
    Run R' s (y.eval L ord b₀).1 (isPlan (y.eval L ord b₀).2 R')
      (x.run L ord s) (64*y.strokes.length) := by
  cases t with
  | @stop a b =>
    rw [Plain.run,FlatLog.eval]
    refine Run.weaken (n:=12) (Run.parseNode (n:=11) ?_) (by simp [FlatLog.strokes])
    refine (h.link a b (.zero ..)).chain (m:=1) ?_
    intro s₁ _ _ h₁ _
    exact h₁.done Maybe.none
  | @lift a b u x z d y t =>
    rw [Plain.run,FlatLog.eval]
    refine Run.weaken (n:=12+1+(64*y.strokes.length+15+1+14)+1) (Run.parseNode ?_)
      (by simp only [FlatLog.strokes,List.length_cons];omega)
    refine (h.loaded b u x z).chain ?_
    intro s₁ _ e₁ h₁ _
    refine (t.submit L ord a u g h₁ (e.trans e₁)).chain ?_
    intro s₂ _ _ h₂ w
    exact h₂.join a b u w

abbrev AnswerOp (q : Room d) (I K : Type) [LinearOrder I] := Op q I K (Ack I K)

def answer (a : X) (u : Option (LayoutPlan I K)) : AnswerOp q I K :=
  fun s => dispatch (match u with
    | none => chain (fetch a s) fun n s => done (.loss n) s
    | some t => done (.win t) s)

theorem Stores.answer (h : Stores R s b₀) (a : X) (e₀ : Maybe R s.pad τ π) :
    Run R s b₀ (isAck (response b₀ a π) R) (Wire.answer a τ s) 4 := by
  cases e₀ with
  | none =>
    simp only [Wire.answer,response]
    refine Run.dispatch (n:=3) ?_
    refine (h.fetch a).chain (m:=1) ?_
    intro s₁ n e₁ h₁ u
    exact h₁.done (Echo.loss u)
  | some g => exact (h.done (P:=isAck _ R) (Echo.win g)).dispatch.weaken (by decide)


end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire
