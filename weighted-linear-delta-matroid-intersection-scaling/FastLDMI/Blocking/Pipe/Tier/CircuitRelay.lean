import FastLDMI.Blocking.Pipe.Tier.CircuitPaths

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


def enclose (L : Finset I) (a : X) (u : Option (LayoutPlan I K)) : Job q I K :=
  fun s => dispatch (match u with
    | none => done none s
    | some t => chain (fetch a s) fun n s => done (some (.put n L (s.val a) t)) s)

theorem Stores.enclose (h : Stores R s b₀) (L : Finset I) (a : X)
    (e₀ : Maybe R s.pad τ π) :
    Run R s b₀ (isPlan (wrap b₀ L a (b₀.val a) π) R)
      (Wire.enclose L a τ s) 4 := by
  cases e₀ with
  | none => exact (h.done (P:=isPlan none R) Maybe.none).dispatch.weaken (by decide)
  | some g =>
    simp only [Wire.enclose,wrap]
    refine Run.dispatch (n:=3) ?_
    refine (h.fetch a).chain (m:=1) ?_
    intro s₁ n e₁ h₁ u
    rw [h₁.val]
    exact h₁.done (Maybe.some (.put u (g.grow e₁)))

def Hop.relay (L : Finset I) (ord : I → X) (a b i j : X) (x : Hop I X K) :
    Job q I K := fun s =>
  chain (x.submit L ord i j s) fun u s =>
  chain (enclose L a u s) (enclose L b)

theorem Paths.relay {x : Hop I X K} {y : PathLog I X K} (t : Paths R p x y)
    (L : Finset I) (ord : I → X) (a b i j : X) (g : R.Refines R') (h : Stores R' s b₀)
    (e : p.Ext s.pad) :
    Run R' s (y.relay L ord a b i j b₀).1 (isPlan (y.relay L ord a b i j b₀).2 R')
      (x.relay L ord a b i j s) (64*y.strokes.length+25) := by
  unfold Hop.relay PathLog.relay
  refine (t.submit L ord i j g h e).chain (m:=9) ?_
  intro s₁ _ _ h₁ u
  refine (h₁.enclose L a u).chain (m:=4) ?_
  intro s₂ _ _ h₂ v
  exact h₂.enclose L b v

def loaded (b e : X) (x : I → K) (z : Bool) (s : Table q I K) :
    Result (Table q I K × Unit) :=
  chain (add e x s) fun _ s => dispatch (if z then link e b 0 s else done () s)

theorem Stores.loaded (h : Stores R s b₀) (b e : X) (x : I → K) (z : Bool) :
    Run R s (FlatLog.loaded b₀ b e x z) (trivialOut I) (Wire.loaded b e x z s) 12 := by
  unfold Wire.loaded FlatLog.loaded
  refine (h.add e x).chain (m:=10) ?_
  intro s₁ _ _ h₁ _
  refine Run.dispatch (n:=9) ?_
  split
  · exact h₁.link e b (.zero ..)
  exact (h₁.done (P:=trivialOut I) trivial).weaken (by decide)


end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire
