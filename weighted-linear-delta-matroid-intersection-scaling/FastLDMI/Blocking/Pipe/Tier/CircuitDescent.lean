import FastLDMI.Blocking.Pipe.Tier.CircuitMany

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

variable [Fintype I] [Fintype X]

variable {w₀ : Zone I X K} {hs : List (Finset I)} {zs : List (Slip I X K)}
    {D : Type} {bs : List (Bid D I K)} {resolution : Resolution D I K}
    {strip : Compact I X K}

variable {z₀ : Slip I X K} {q₀ : Room w₀.plan.slot} {ρ σ : Result (Panel I × List (Ack I K))}


/-- A first-order pass. Only physical inputs, immutable table handles
and locally produced outputs appear as arguments. The stack descent
is bounded by the number of layers. -/
def descend (w : Zone I X K) (q : Room w.plan.slot) (bot : List (Reply I K)) :
    Finset I → List (Finset I) → List (Slip I X K) → Shipment I K
  | L,H::hs,z::zs =>
    let r := descend w q bot (reduced w L H).value hs zs
    let a := Parser.decode z.2 r.value.2
    let b := up w q L H r z.1 a.value
    ⟨b.value,fields 2 + callWith 2 + a.cost + b.cost⟩
  | _,_,_ => origin bot

def parseTime (zs : List (Slip I X K)) :=
  2048*((zs.map Slip.cost).sum+zs.length)

variable {bot : List (Reply I K)}

theorem Layers.descend (c : Layers w₀ q₀ bot L hs zs ρ) :
    (Wire.descend w₀ q₀ bot L hs zs).value = ρ.value ∧
      (Wire.descend w₀ q₀ bot L hs zs).cost ≤ ρ.cost + parseTime zs := by
  induction c with
  | last => exact ⟨rfl,Nat.le_add_right _ _⟩
  | @next L H hs zs z r qs _ t ih =>
    obtain ⟨e,k⟩ := Parser.decode_ok t
    obtain ⟨a,b⟩ := ih
    simp only [Wire.descend,up,a,e,true_and]
    simp only [parseTime,List.map_cons,List.sum_cons,List.length_cons,Slip.cost] at b ⊢
    scalar_charges

/-- The answer and time are projections of one deterministic recursive
procedure. No trace or parse tree is an input to this procedure. -/
def direct (w : Zone I X K) (q : Room w.plan.slot) (hs : List (Finset I))
    (bs : List (Bid D I K)) (strip : Compact I X K) : Result (Lite.Chart D I K) :=
  compile strip.flags bs (descend w q strip.bottom w.live hs strip.layers)

theorem BuildsChart.direct {y : Result (Lite.Chart D I K)}
    (t : BuildsChart w₀ q₀ hs bs strip y) :
    (Wire.direct w₀ q₀ hs bs strip).value = y.value ∧
    (Wire.direct w₀ q₀ hs bs strip).cost ≤ y.cost + parseTime strip.layers := by
  obtain ⟨ρ,c,rfl⟩ := t
  obtain ⟨a,b⟩ := c.descend
  simp only [Wire.direct,compile,conclude,a,true_and]
  omega


end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire
