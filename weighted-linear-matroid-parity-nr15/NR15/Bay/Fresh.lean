import NR15.Cove.Law
import NR15.Root.HighPoint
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
open NR53.Branched.Rescan.Period
namespace Return
variable (a : Return δ k x)

theorem regular : Cove.Regular a.request := by
  obtain ⟨C,π,f⟩ := a.q.z.e.filed
  have h := a.q.z.e.job.side
  rw [row_bits,a.q.z.e.job.rows] at h
  exact Cove.finished a.r.receipt f a.q.z.e.colors h

theorem canonical : Canonical a.hub ∧ Cedar.Unique a.hub :=
  Cove.canonical a.posted a.regular rfl

theorem untied : Reduce.Peel.Wide (copy a.request).1.width (copy a.request).1.archive := by
  obtain ⟨α,q,b⟩ := a.r.receipt.relay (newer:=alloc x)
  exact Mast.retained (y:=a.request) a.first (Cove.wide a.r.receipt) b

theorem clean : Mast.Clean a.frame := by
  have y := Feed.access a.fit (t₁ x).rows (t₁ x).pairs (reply x) (0,0,false)
  exact Bound.Broad.of_file (x:=(Feed.station (page x) a.board).1.1.1.1)
    rfl rfl y.towers a.fit.nested a.untied


def output (g : Grid F) : Body F := ⟨t₁ x,a.frame,g,turn₁ x,Restart.serial a.request,a.marked⟩

theorem valid {g : Grid F} (h : Window.Displays (wide₁ x) a.hub g) (u : 4194304 ≤ c) :
    (a.output g).Valid c :=
  Body.ready (v:=a.output g) u x.room a.clean (a.fresh le_rfl) a.priority a.after.2.2 a.tall
    (a.store h) a.canonical.1 a.canonical.2 a.tip

end Return


end NR15.Bay
