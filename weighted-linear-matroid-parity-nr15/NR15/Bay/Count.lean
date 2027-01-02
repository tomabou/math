import NR15.Bay.Case
import NR15.Pier.Resources
import NR15.Regrade.Read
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

open NR53.Phys.Reader.Collect
variable (a : Attempt F c)

theorem room : Bar.Room (wide₁ a) (rank₁ a) (threshold (t₁ a) (turn₁ a))
    (limit a) (fund a) (block a) :=
  Pier.resources _ _ a.room (saved a)

theorem runs : runsReady (warehouse (ground a)) :=
  (saved a).full.reader_ready (Renew.fresh_sums
    (m:=Chart.renew (Renew.page (t₁ a) (s₁ a) (reply a)) (s₁ a).2.2))

theorem initial : Bar.Count (wide₁ a) (fund a) 0 (field a) := by
  have w := (wide_total (t₁ a)).trans (buffer_N _)
  have e : 20*((t₁ a).pairs+(t₁ a).rows) ≤ fund a := by
    unfold Root.High.wide at w
    exact show _ ≤ buffer (t₁ a) by omega
  have y : Renew.Fresh (ground a) (fund a) := (a.v.marked.permitted a.correct).pristine e
  have g := y.light ((high_pos _).trans ((high_le _).trans w)) (runs a)
  exact ⟨g.mass,g.lengths⟩

end NR15.Bay
