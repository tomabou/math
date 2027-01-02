import NR15.Cascade.Inputs
import NR15.Cut.Room
import NR15.Bay.Mooring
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

open NR15.Root.High.Logbook NR15.Cut
open NR53.Repair.Actual.Forest
variable {a : Return δ k x} {key : Mem ℕ} {fare : ℕ}

open NR15.Cascade


namespace Return
variable (a : Return δ k x) (key : Mem ℕ)
abbrev pre := Cascade.data (wide₁ x) (rank₁ x) (Run.panel x) a.q.out.2.1 a.q.out.2.2.1
  a.q.out.2.2.2 (mask x) (scale₁ x) key
abbrev post := Cascade.data (wide₁ x) (rank₁ x) (block x) a.board.2.1 a.board.2.2.1
  a.board.2.2.2 (mask x) (scale₁ x) key
abbrev ascent := Cascade.forward (a.pre key) a.q.whole.2.1
abbrev exchange := Transmit.cross (rank₁ x) (wide₁ x) a.tags (a.ascent key)
abbrev result := Cascade.rewind (a.post key) (a.exchange key)
abbrev returnGrid := a.canvas (a.result key).1
abbrev delta := a.shift * Root.High.Logbook.residual a.q.out.2.1 a.q.z.hit
  (fun i : Fin (wide₁ x) => key i.val)
abbrev repair := Cascade.back a.board.2.1 a.q.z.hit (scale₁ x)
  (fun i => key i.val) (a.delta key)
end Return

namespace Proof
variable (pf : Proof a key fare)
include pf

theorem crossed :
    Handoff.Twin (rank₁ x) (wide₁ x) (Repair.transport (a.delta key) a.vector)
      (a.exchange key) := by
  have u := Cascade.earlier (p:=scale₁ x) a.q.before pf.common.start a.q.window.1
  have r := Transmit.switched pf.shifted u
  rw [carried] at r
  exact r

theorem display :
    Window.Displays (wide₁ x) a.hub (a.returnGrid key) := by
  have t := Cascade.later a.later pf.common.last (a.short _) pf.crossed
  exact a.displays (pf.recover a.q.z.hit (a.repair key)
    (Cascade.multiply a.board_order _ _ _ _)) t.fst

end Proof

end NR15.Bay
