import NR15.Boat.Both
import NR15.Boat.Tags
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


abbrev raw := readable (wide₁ x) a.frame.1.2.2.1.2.1

theorem finalNames :
    Names (Branched.layout a.q.z.τ) a.frame.1.2.2.1.2.2 :=
  Boat.label (c₁:=a.board.2.2.1) a.first a.ready

theorem finalPrice :
    a.raw = Logbook.cut a.blank (Repair.transport a.shift
      (Repair.transport a.q.G (readable (wide₁ x) (matrix x)))) := by
  have t := (a.ready.rates (c₁:=a.board.2.2.1)).2.2.1
  exact t.trans (congrArg (Logbook.cut a.blank) a.composed)

end Return

theorem Proof.second_move (pf : Proof a key fare) :
    Courier.Status a.shift a.blank a.keepers (rank₁ x) a.tags :=
  Boat.status a.turns.unit pf.shifted.grid (paired a.turns)
    pf.shifted.entries (Boat.clear a.first a.ready a.posted.valid)

namespace Return

end Return
end NR15.Bay
