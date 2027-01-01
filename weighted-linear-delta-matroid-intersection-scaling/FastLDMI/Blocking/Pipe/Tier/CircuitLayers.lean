import FastLDMI.Blocking.Pipe.Tier.CircuitLayer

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

variable {z₀ : Slip I X K} {q₀ : Room w₀.plan.slot} {ρ σ : Result (Panel I × List (Ack I K))}


abbrev Shipment (I K : Type) [LinearOrder I] := Result (Panel I × List (Ack I K))

def origin (rs : List (Reply I K)) : Shipment I K :=
  let u := bottom rs
  ⟨(Panel.start I,u.value),2*test1 + fields 2 + callWith 1 + u.cost +
    2*formNode 0 + push1 + formNode 2 + formNode 2 + produce 2⟩

/-- Generate the next live mask by the scalar mask loop. -/
def reduced (w : Zone I X K) (L H : Finset I) : Result (Finset I) :=
  ⟨L \ H,(omitCode K w.dia).time (L,H)⟩

def up (w : Zone I X K) (q : Room w.plan.slot) (L H : Finset I) (r : Shipment I K)
    (ds : List Bool) (ts : List (Turn I X K)) : Shipment I K :=
  let t := layer ((w.atLive L).slab H) q r.value.1 ds ts
  ⟨t.value,2*readNode 2 + fields 2 + callWith 2 + (reduced w L H).cost +
    callWith 6 + r.cost + fields 2 + fields 8 + formNode 8 + callWith 5 + t.cost + produce 2⟩

/-- The recursive call consumes the next layer, then the return stream
is read once, in order. Parsing is specified by Read. Its tag tests and
payload reads are charged inside Turn.run and its subroutines. -/
inductive Layers (w : Zone I X K) (q : Room w.plan.slot) (bot : List (Reply I K)) :
    Finset I → List (Finset I) → List (Slip I X K) → Shipment I K → Prop
  | last {L} : Layers w q bot L [] [] (origin bot)
  | next {L H hs zs z r qs} :
      Layers w q bot (reduced w L H).value hs zs r →
      Read z.2 r.value.2 qs →
      Layers w q bot L (H::hs) (z::zs) (up w q L H r z.1 qs)

theorem Layers.unique (h : Layers w₀ q₀ rs H hs zs ρ) (v : Layers w₀ q₀ rs H hs zs σ) :
    ρ = σ := by
  induction h generalizing σ with
  | last => cases v;rfl
  | next _ t ih =>
    cases v with
    | next a b =>
      obtain rfl := ih a
      rw [t.unique b]

def layerTime (w : Zone I X K) (q : Room w.plan.slot)
    (rs : List (Reply I K)) (zs : List (Slip I X K)) :=
  2*setup w q*(zs.length+1) + price q*volume rs zs


end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire
