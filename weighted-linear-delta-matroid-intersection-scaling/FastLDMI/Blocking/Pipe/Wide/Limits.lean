import FastLDMI.Blocking.Pipe.Wide.Reprice

namespace FastLDMI.Blocking.Tree.Tier.Wide
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section
set_option synthInstance.maxSize 1800
variable {V W D K : Type} [Field K] [DecidableEq K]
  {n k c t C : ℕ} {d : Curve.Sizes}
  {θ : MM.Kernels} {z : Slots} {bal : Curve.Balanced d}
open Mosaic Archive BandInput
variable {m₀ : Archive.State d K} {c₀ : Archive.Context d K}
    {z₀ : BandInput d V W D K} {x : Tools} {ω : Swift.Reader}
    {y₀ : Result (Reply d D K)} {out₀ : z₀.Log (current z₀)}
    {L₀ H₀ P₀ F₀ U₀ : SetOf d} {r₀ : Claim d D} {E₀ : Numeric.Table d.capacity K}
    {j₀ : Shift d V W K} {ℓ₀ : Local d K}

theorem Passage.reprice {w : ℕ}
    (p : Passage j₀ z₀ y₀.value out₀ P₀ F₀ ℓ₀ bal x k L₀)
    (e : j₀.table.pending.length ≤ w) :
    Passage j₀ z₀ y₀.value out₀ P₀ F₀ ℓ₀ bal x w L₀ :=
  ⟨⟨⟨p.arrived.toEligible,e,p.arrived.diagonal⟩,p.arrived.cursors,p.arrived.colors⟩,
    p.valid,p.paid,p.cold⟩


end
end FastLDMI.Blocking.Tree.Tier.Wide
