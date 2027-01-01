import FastLDMI.Blocking.Pipe.Tier.CircuitUp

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


theorem layers_ok (q : Room w₀.plan.slot) (a : Guide w₀.matrix w₀.sources w₀.live)
    (v : Packed w₀ rs L hs zs rt) :
    ∃ ρ, Layers w₀ q rs L hs zs ρ ∧
      Issued w₀.matrix w₀.sources w₀.live w₀.plan.base (L \ w₀.sources)
        (Panel.start I) rt ρ (130*volume rs zs) (layerTime w₀ q rs zs) := by
  induction v with
  | last v => exact ⟨_,.last,origin_ok w₀ q _ v⟩
  | @next L H hs zs z ys ps v r g ih =>
    obtain ⟨ρ,c,j⟩ := ih
    have inc : (L \ H) \ w₀.sources ⊆ L \ w₀.sources :=
      sdiff_subset_sdiff sdiff_subset Subset.rfl
    have e := aligned (sent_move j.sent (.refl _) inc)
    obtain ⟨qs,u,t⟩ := stream r e
    have k := layer_ok (w₀:=(w₀.atLive L).slab H) q a j.ok g r t
    refine ⟨_,.next c u,k.ok,j.move.trans k.move,k.sent,?_,?_⟩
    · apply k.growth.trans
      have b := j.growth
      simp only [volume,List.map_cons,List.sum_cons] at b ⊢
      omega
    exact up_ok w₀ q L H j.cost k.cost

def conclude (ds : List Bool) (bs : List (Bid D I K)) (ρ : Shipment I K) :
    Result (Lite.Chart D I K) :=
  let xs := refill ds ρ.value.2
  let r := inspect bs xs.value
  let t := finish ρ.value.1 r.value
  ⟨t.value,fields 3 + callWith 2 + xs.cost + callWith 2 + r.cost + callWith 2 +
    t.cost + produce 1⟩

def compile (ds : List Bool) (bs : List (Bid D I K)) (ρ : Shipment I K) :
    Result (Lite.Chart D I K) :=
  let t := conclude ds bs ρ
  ⟨t.value,fields 5 + callWith 6 + ρ.cost + callWith 3 + t.cost + produce 1⟩

def BuildsChart (w : Zone I X K) (q : Room w.plan.slot) (hs : List (Finset I))
    (bs : List (Bid D I K)) (t : Compact I X K) (y : Result (Lite.Chart D I K)) :=
  ∃ ρ, Layers w q t.bottom w.live hs t.layers ρ ∧ y = compile t.flags bs ρ

theorem BuildsChart.unique {y y' : Result (Lite.Chart D I K)}
    (v : BuildsChart w₀ q₀ hs bs strip y) (u : BuildsChart w₀ q₀ hs bs strip y') : y = y' := by
  obtain ⟨ρ,c,rfl⟩ := v
  obtain ⟨σ,b,rfl⟩ := u
  rw [c.unique b]


end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire
