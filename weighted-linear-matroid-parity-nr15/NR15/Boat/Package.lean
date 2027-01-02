import NR15.Boat.Seal
import NR15.Boat.Double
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

open NR15.Root.High.Logbook NR15.Boat
open NR53.Repair.Actual.Forest
variable {a : Return δ k x} {key : Mem ℕ} {fare : ℕ}

open NR53.Branched.Refill NR53.Repair NR53.Skew Matrix
open NR53.Branched.Rescan.Period NR53.Phys.Uncut NR15.Flag
namespace Return
variable (a : Return δ k x)


def cargo : Boat.Bundle F := ((wide₁ x,rank₁ x),a.mix,a.tags,a.blank)

end Return

theorem Proof.double (pf : Proof a key fare) : Boat.Double a.keepers (readable (wide₁ x) (matrix x))
    a.raw (rank₁ x) a.cargo a.q.G a.shift :=
  ⟨rfl,a.first_move,Boat.paired a.q.trip.floor.update.move,pf.second_move,a.finalPrice⟩

namespace Return

end Return
end NR15.Bay
