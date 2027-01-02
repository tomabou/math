import NR15.Bay.Fresh
import NR15.Cove.Dock
import NR15.Root.HiRain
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


open NR15.Root.High.Logbook
open NR53.Repair.Actual.Forest
namespace Return
variable (a : Return δ k x)
local notation "n₁" => wide₁ x
local notation "d₁" => rank₁ x

theorem lawful : Cedar.Legal n₁ a.request.2.2 := by
  obtain ⟨_,_,_,_,e⟩ := a.r.receipt.slice (newer:=alloc x)
  obtain ⟨_,w⟩ := e.tape.kept
  exact Cedar.legal w e.tape.size

def canvas (u : Grid F) : Grid F :=
  finalTable n₁ d₁ (fun i j => u (i-1) (j-1)) a.pack.2.2

theorem displays {C : Matrix (Fin n₁) (Fin n₁) F} {Y : Grid F}
    (e : readable n₁ a.board.1 = Uncut.change C (Old.basis n₁ a.board.2.1 a.board.2.1.1))
    (v : Handoff.Table d₁ n₁ C Y) :
    Window.Displays n₁ a.hub (a.canvas Y) := by
  refine Cove.show_grid (C:=C) (R:=a.request) (c₁:=a.board.2.2.1) a.ready a.lawful a.posted.valid e ?_
  exact close_table _ (W:=fun i j => Y (i-1) (j-1)) (fun i j g => v i j g j.isLt)

end Return


end NR15.Bay
