import FastLDMI.Blocking.Pipe.Tier.CircuitLayers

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


theorem origin_ok (w : Zone I X K) (q : Room w.plan.slot) (H : Finset I)
    (v : ∀ r ∈ rs, seedAnswer r) :
    Issued w.matrix w.sources w.live w.plan.base (H \ w.sources) (Panel.start I)
      rs (origin rs) (130*volume (X:=X) rs []) (layerTime w q rs []) := by
  have e := bottom_ok (α:=Panel.start I) (A:=w.matrix) (S:=w.sources) (L:=w.live)
    (φ:=w.plan.base) (T:=H \ w.sources) v
  refine ⟨Panel.start_ok ..,.refl _,e.1,Nat.le_add_right _ _,?_⟩
  have t := e.2
  simp only [origin,layerTime,setup,price,volume,List.length_nil,List.map_nil,
    List.sum_nil,Nat.mul_add,Nat.add_mul,Nat.mul_assoc,one_mul]
  scalar_charges

theorem up_ok (w : Zone I X K) (q : Room w.plan.slot) (L H : Finset I)
    {ts : List (Turn I X K)} (u : ρ.cost ≤ layerTime w q rs zs)
    (v : (layer ((w.atLive L).slab H) q ρ.value.1 z₀.1 ts).cost ≤
      setup w q + price q*z₀.cost) :
    (up w q L H ρ z₀.1 ts).cost ≤ layerTime w q rs (z₀::zs) := by
  have r := (omitCode K w.dia).bounded (L,H)
  have a : 2*readNode 2 + fields 2 + callWith 2 + (reduced w L H).cost +
      callWith 6 + fields 2 + fields 8 + formNode 8 + callWith 5 + produce 2 ≤ setup w q := by
    simp only [reduced,setup]
    scalar_charges
  simp only [up,layerTime,List.length_cons,volume,List.map_cons,List.sum_cons,Nat.mul_add,
    Nat.mul_one] at u ⊢
  omega

theorem packed_length (h : Packed w₀ rs L hs zs rt) : zs.length = hs.length := by
  induction h with
  | last => rfl
  | next _ _ _ ih => exact congrArg Nat.succ ih


end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire
