import FastLDMI.Blocking.Pipe.Tier.CircuitAll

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


/-- A bound with the setup and per-token factors still separate. -/
def allowance (w : Zone I X K) (q : Room w.plan.slot) (h : ℕ) (n : ℕ) :=
  2*setup w q*(h+1) + price q*n + 10000*(n+1)

theorem compile_ok {J : Type} {ℓ : Memo.Link J I K} {out : Ending D ℓ}
    (q : Room w₀.plan.slot) (a : Guide w₀.matrix w₀.sources w₀.live)
    (b : Palette w₀.matrix w₀.sources w₀.live w₀.plan.base)
    (g : VerifiedPeriod w₀.matrix w₀.sources w₀.live w₀.plan.base out)
    (u : Lite.Obtained w₀ hs bs strip (reportEnding out)) :
    ∃ y, BuildsChart w₀ q hs bs strip y ∧
      Closed w₀.matrix w₀.sources w₀.live w₀.plan.base out.colors out.winner y
        (1+134*strip.volume) (allowance w₀ q hs.length strip.volume) := by
  have m (t) (e : out.winner = some t) : RestorePlan.words t.plan ≤ 2*strip.volume :=
    obtained_mass (request:=t.request) u (by rw [reportEnding];simp only [e,Option.map_some])
  obtain ⟨rs,h,k⟩ := u
  obtain ⟨ρ,c,j⟩ := layers_ok q a h
  obtain ⟨f,t,l⟩ := refill_ok strip.flags j.sent
  obtain ⟨r,v⟩ := inspect_ok bs f a b (fun _ e => e.1)
  rw [k] at r v
  have d := finish_ok (winner:=out.winner) j.ok r v (fun t e => (g.won t e).fits) m
  refine ⟨_,⟨ρ,c,rfl⟩,d.encodes,?_,?_⟩
  · apply d.size.trans
    have p := j.growth
    have i : (Panel.start I).size = 1 := rfl
    simp only [volume,Compact.volume] at p ⊢
    omega
  have i := inspect_cost bs (refill strip.flags ρ.value.2).value
  have p := d.cost
  have e := j.cost
  have y := packed_length h
  have z := Nat.mul_le_mul_left (price q)
    (show volume strip.bottom strip.layers ≤ strip.volume by unfold volume Compact.volume;omega)
  simp only [layerTime,y] at e
  have f₀ : strip.flags.length ≤ strip.volume := by unfold Compact.volume;omega
  simp only [compile,conclude,allowance]
  scalar_charges


end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire
