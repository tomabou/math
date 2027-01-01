import FastLDMI.Blocking.Pipe.Tier.CircuitPathSteps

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


def Hop.run (L : Finset I) (ord : I → X) : Hop I X K → Job q I K
  | .leaf e r,s => parseNode (Wire.leaf e r s)
  | .cut _ i _ x,s => parseNode (chain (x.run L ord s) (rise L ord i))
  | .resume e _ a x y,s =>
    parseNode (chain (x.run L ord s) fun _ s =>
      chain (attach a e e s) fun _ s => y.run L ord s)

theorem Paths.run {x : Hop I X K} {y : PathLog I X K} (t : Paths R p x y)
    (L : Finset I) (ord : I → X) (g : R.Refines R') (h : Stores R' s b₀)
    (e : p.Ext s.pad) :
    Run R' s (y.eval L ord b₀).1 (isPlan (y.eval L ord b₀).2 R')
      (x.run L ord s) (64*y.strokes.length) := by
  induction t generalizing s b₀ with
  | @leaf a u v w =>
    rw [Hop.run,PathLog.eval]
    exact (h.leaf a ((w.later g).grow e)).parseNode.weaken (m:=64) (by decide)
  | @cut a i b x y _ ih =>
    rw [Hop.run,PathLog.eval]
    refine Run.weaken (n:=64*y.strokes.length+1+4+1) (Run.parseNode ?_)
      (by simp only [PathLog.strokes,List.length_cons];omega)
    refine (ih h e).chain ?_
    intro s₁ _ _ h₁ u
    exact h₁.rise L ord i u
  | @resume i _ a x y z w _ _ ih jh =>
    rw [Hop.run,PathLog.eval]
    refine Run.weaken (n:=64*y.strokes.length+1+(11+1+64*w.strokes.length)+1)
      (Run.parseNode ?_) (by simp only [PathLog.strokes,List.length_cons,List.length_append];omega)
    refine (ih h e).chain ?_
    intro s₁ _ e₁ h₁ _
    refine (h₁.attach a i i).chain ?_
    intro s₂ _ e₂ h₂ _
    exact jh h₂ (e.trans (e₁.trans e₂))

def Hop.submit (L : Finset I) (ord : I → X) (a b : X) (x : Hop I X K) :
    Job q I K := fun s => chain (x.run L ord s) (join a b b)

theorem Paths.submit {x : Hop I X K} {y : PathLog I X K} (t : Paths R p x y)
    (L : Finset I) (ord : I → X) (a b : X) (g : R.Refines R') (h : Stores R' s b₀)
    (e : p.Ext s.pad) :
    Run R' s (y.submit L ord a b b₀).1 (isPlan (y.submit L ord a b b₀).2 R')
      (x.submit L ord a b s) (64*y.strokes.length+1+14) := by
  unfold Hop.submit PathLog.submit
  refine (t.run L ord g h e).chain ?_
  intro s₁ _ _ h₁ u
  exact h₁.join a b b u


end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire
