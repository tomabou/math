import NR15.Bay.Posted
import NR15.Marina.Heat
import NR15.Shoal.Cost
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Bay

open NR53 NR53.Phys NR53.Front NR53.Branched NR53.Branched.Restart
open NR53.Substitute.Pool NR15.Flag NR15.Tier NR15.Tier.Market NR15.Cedar Finset
open NR15.Root.High NR15.Flag.Aux.Epoch
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ}
  {t : Digit.Stage F} {s y : Digit.Frame F} {u : Ordinary.Answer}
  {b m n h k N M D G H Q g j c : ℕ} {o : Root.Output} {grid : Grid F}
open NR15.Pier NR15.Pier.Item NR15.Root.High.Glide
open NR53.Phys.Reader NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle
open NR53.Branched.Rescan.Renew NR53.Wedge NR53.Phase
variable {x : Attempt F c}

open NR53.Repair.Actual.Forest
namespace Run
variable (q : Run x)
abbrev original :=
  Chart.update (t₁ x).pairs (wide₁ x) (poi x) (alloc x) (slips q.floor) (matrix x).2 (ground x).2.2
abbrev marked := q.group.hot_revise (hot F) (alloc x) q.original

theorem leaf : Chart.Recorded (t₁ x).array.matrix (occupied x) (Branched.layout q.z.τ)
    q.group.start q.original := by
  have b := (saved x).tracks.recorded (n:=wide₁ x) rfl q.z.e.job.holds.names
  exact Marina.recorded q.trip.file b q.z.e.job.holds

theorem account : Chart.Recorded (t₁ x).array.matrix (occupied x) (Branched.layout q.z.τ)
    q.out.1 q.marked := by
  obtain ⟨_,_,_,_,b,_⟩ := q.trip.floor.lower.low.board
  exact Marina.convert_marks b q.z.e.job.observe q.trip.floor.lower.low.small
    (printer F) (hot_solves F) q.leaf

theorem measure :
    q.group.measure ≤ q.group.base +
      120000000*Observed.rate (reach₁ x) (block x)*x.count := by
  have r := q.trip.floor.lower.measure q.trip.floor.smooth.allowed q.z.e.job.observe
  have u : (q.group.changed (t₁ x).pairs).card = x.count := congrArg Finset.card (switches x)
  change q.group.measure ≤ q.group.base + 120000000*Observed.rate (reach₁ x) (block x)*
    ((q.group.changed (t₁ x).pairs).card:ℝ) at r
  rw [u] at r
  exact r
end Run

end NR15.Bay
