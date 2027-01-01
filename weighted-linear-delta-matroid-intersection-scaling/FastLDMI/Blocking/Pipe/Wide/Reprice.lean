import FastLDMI.Blocking.Pipe.Wide.Success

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
variable (v : Session m₀ c₀ z₀ x bal k c t y₀ out₀)
include v
/-- The fee schedule is used only in the proof. The report and the full log,
including the executed requests, are unchanged when we strengthen a width bound. -/
theorem Session.reprice {w c' t' : ℕ} (a : Covers x d w c' t')
    (l : d.capacity*w*d.bulk ≤ c'*d.trail) (e : z₀.table.pending.length ≤ w) :
    Session m₀ c₀ z₀ x bal w c' t' y₀ out₀ := by
  have b : Wall.height m₀.cache 0 := by rw [←v.arrival.cache];exact v.feed.diagonal
  have o := admitted v.arrival v.ready a e b
  obtain ⟨p,s,y,_⟩ := v.certified.delivered
  subst y₀
  have y := (o.activation a).2
  refine ⟨v.arrival,v.ready,a,o.toFeed,s.ordered,s.solved,⟨p,s,rfl,received a e s⟩,
    s.choice,s.colors,?_,?_,?_,expense a o.toFeed l s,?_⟩
  all_goals simp only [issue,o.entered a,initial]
  · exact y.1
  exact y.2

end
end FastLDMI.Blocking.Tree.Tier.Wide
