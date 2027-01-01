import FastLDMI.Blocking.Pipe.Tier.CircuitStream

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


abbrev Job (q : Room d) (I K : Type) [LinearOrder I] :=
  Op q I K (Option (LayoutPlan I K))

def leaf (e : X) (r : Ack I K) : Job q I K := fun s =>
  dispatch (match r with
    | .loss i => chain (link e e i s) fun _ s => done none s
    | .win t => done (some t) s)

theorem Stores.leaf (h : Stores R s b₀) (e : X) (e₀ : Echo R s.pad rx ry) :
    Run R s (commit b₀ e ry) (isPlan (planOf ry) R) (Wire.leaf e rx s) 12 := by
  cases e₀ with
  | win g =>
    exact ((h.done (P:=isPlan (some _) R) (Maybe.some g)).dispatch).weaken (by decide)
  | loss g =>
    simp only [Wire.leaf,commit,planOf,Memo.record]
    refine Run.dispatch (n:=11) ?_
    refine (h.link e e g).chain (m:=1) ?_
    intro s₁ _ _ h₁ _
    exact h₁.done Maybe.none

def rise (L : Finset I) (ord : I → X) (i : I) (t : Option (LayoutPlan I K)) :
    Job q I K := fun s =>
  dispatch (match t with
    | none => done none s
    | some u =>
      let a := ord i
      chain (fetch a s) fun n s => done (some (.add i (.put n L (s.val a) u))) s)

theorem Stores.rise (h : Stores R s b₀) (L : Finset I) (ord : I → X) (i : I)
    (e₀ : Maybe R s.pad τ π) :
    Run R s b₀ (isPlan (PathLog.rise L ord i (b₀,π)).2 R)
      (Wire.rise L ord i τ s) 4 := by
  cases e₀ with
  | none =>
    exact (h.done (P:=isPlan none R) Maybe.none).dispatch.weaken (by decide)
  | some g =>
    simp only [Wire.rise,PathLog.rise,Option.map_some]
    refine Run.dispatch (n:=3) ?_
    refine (h.fetch (ord i)).chain (m:=1) ?_
    intro s₁ n e₁ h₁ u
    rw [h₁.val]
    exact h₁.done (Maybe.some (.add (.put u (g.grow e₁))))

def join (a b e : X) (t : Option (LayoutPlan I K)) : Job q I K := fun s =>
  dispatch (match t with
    | none => chain (attach a b e s) fun _ s => done none s
    | some u => done (some u) s)

theorem Stores.join (h : Stores R s b₀) (a b e : X) (e₀ : Maybe R s.pad τ π) :
    Run R s (PathLog.attach a b e (b₀,π)).1
      (isPlan (PathLog.attach a b e (b₀,π)).2 R) (Wire.join a b e τ s) 14 := by
  cases e₀ with
  | some g =>
    exact (h.done (P:=isPlan (some _) R) (Maybe.some g)).dispatch.weaken (by decide)
  | none =>
    simp only [Wire.join,PathLog.attach]
    refine Run.dispatch (n:=13) ?_
    refine (h.attach a b e).chain (m:=1) ?_
    intro s₁ _ _ h₁ _
    exact h₁.done Maybe.none


end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire
