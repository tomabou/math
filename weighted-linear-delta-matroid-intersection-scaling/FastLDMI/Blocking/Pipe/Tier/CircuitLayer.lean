import FastLDMI.Blocking.Pipe.Tier.CircuitClose
import FastLDMI.Blocking.Pipe.Tier.CircuitBoot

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


def price (q : Room d) := 1000 * (rate q + 1)

def setup (w : Zone I X K) (q : Room w.plan.slot) :=
  2*10^6*(1+w.dia.len+w.dex.len) + rate q

def layer (w : Zone I X K) (q : Room w.plan.slot) (α : Panel I)
    (bs : List Bool) (ts : List (Turn I X K)) : Result (Panel I × List (Ack I K)) :=
  let s := boot w q α
  let y := batch w.matrix w.live w.plan.ord ts s.value
  let r := refill bs y.value.2
  ⟨(y.value.1,r.value),callWith 3 + s.cost + fields 4 + callWith 5 +
    y.cost + fields 2 + callWith 2 + r.cost + produce 2⟩

theorem layer_ok (q : Room w₀.plan.slot) (a : Guide w₀.matrix w₀.sources L)
    (k : α.Ok w₀.matrix w₀.sources L w₀.plan.base)
    (g : GoodLayer w₀ L z₀ ps) (v : Reading z₀.2 rs ps)
    (h : List.Forall₂ (Turns (α.frame w₀.sources L w₀.plan.base w₀.T) α.pad) qs ps) :
    Issued w₀.matrix w₀.sources L w₀.plan.base w₀.T α (fill z₀.1 (readPackets w₀ ps).2)
      (layer w₀ q α z₀.1 qs) (130*z₀.cost) (setup w₀ q + price q*z₀.cost) := by
  obtain ⟨e,b,u⟩ := boot_ok q k g.earlier g.palette g.order
  have r := b.batch (ord:=w₀.plan.ord) a g.earlier h (by rw [e];exact .refl _)
    (by rw [v.strokes];exact g.split) g.masks
  rw [v.strokes,e,boot_credit,Nat.add_zero] at r
  obtain ⟨t,y,_⟩ := refill_ok z₀.1 r.sent
  refine ⟨r.ok,r.move,t,?_,?_⟩
  · have z := r.growth
    simp only [layer,Slip.cost]
    omega
  have z := r.cost
  simp only [layer,setup,price,Slip.cost,Nat.add_mul,Nat.mul_add,Nat.mul_assoc,
    one_mul,Nat.mul_comm z₀.2.length (rate q)] at z ⊢
  scalar_charges


end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire
