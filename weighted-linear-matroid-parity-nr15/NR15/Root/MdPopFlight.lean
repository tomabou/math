import NR15.Root.MdOpenClear
import NR15.Root.MdOpenSignal
import NR15.Root.MdOpenChooser
import NR15.Root.MdFolioAcquit
import NR15.Stairs.Birth
import NR15.Root.MdFolioRaw
import NR15.Root.MdFileDues
import NR15.Roll.Done
import NR15.Root.MdTrial

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

noncomputable section
namespace NR15.Root.Cargo
open NR53 NR53.Nested NR53.Branched NR53.Branched.UpperFile
open NR53.Phys NR53.Phys.Reader NR53.Repair NR53.Repair.Actual
open NR53.Wedge Spin Spin.Deferred Spin.Deferred.Nested Wedge.Recover
open NR53.Wedge.Spin.Deferred.Ledger Ledger.Masks Ledger.Masks.Palette Ledger.Columns
open NR53.Postorder.Split
open NR53.Front (Pile)
open Finset Matrix Module Skew NR15.Root.Mid NR15.Root.Weave NR15.Root.Pivot
open NR15.Root.Rank NR15.Root.Slice NR15.Root.Needles
open NR53.Wedge.Spin.Deferred.Nested.Cut
open NR53.Phys.Reader.Collect.Balance NR53.Repair.Actual.Forest
open NR53.Postorder.Split.Pages.Compressed NR15.Run
open NR53.Repair.Actual.Middle.Veil.Prefixes
open scoped Classical

variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ} {δ : ℝ}
    {t : ℝ} {C : ℕ} {solver : NR53.Recovery.Book.Solver F}

open NR53.Recovery.Mid.Fir

open NR15.Stairs

abbrev Pop (F : Type) := (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) ×
  Live F × Cell F × Mem Bool × Mem Bool

def popAt (n p r d N H a b L M : ℕ) (y : Live F) (cell : Cell F) (x j : Mem Bool) :
    Pop F := ((n,p,r,d,N,H,a,b,L,M),y,cell,x,j)

namespace Pop
variable (u : Pop F)
abbrev dim := u.1.1
abbrev pairs := u.1.2.1
abbrev rank := u.1.2.2.1
abbrev lights := u.1.2.2.2.1
abbrev limits := u.1.2.2.2.2
abbrev total := u.limits.1
abbrev high := u.limits.2.1
abbrev low := u.limits.2.2.1
abbrev cutoff := u.limits.2.2.2.1
abbrev backWidth := u.limits.2.2.2.2.1
abbrev side := u.limits.2.2.2.2.2
abbrev live := u.2.1
abbrev cell := u.2.2.1
abbrev box₀ := u.cell.2
abbrev cold := u.box₀.1.1
abbrev book₀ := u.box₀.1.2
abbrev patch := u.box₀.2.1.1
abbrev active := u.box₀.2.1.2
abbrev flags := u.box₀.2.2
abbrev start := u.2.2.2.1
abbrev now := u.2.2.2.2

def trip := packBack u.dim u.lights u.total u.high u.low u.cutoff u.backWidth u.active
  u.cell.1.1 u.cell.1.2 u.live.1 u.live.2.1 u.rank u.live.2.2
def mixed := u.trip.data.1.1.1
def log := u.trip.data.1.2
def labels := u.trip.data.2.1
def draft := chooseAt u.total u.high u.low u.cutoff u.side u.mixed u.cold u.log u.active u.flags

variable (solver : NR53.Recovery.Book.Solver F)
def chosen := u.draft.mark solver
def reveal := unwrap u.dim u.total u.high u.low u.cutoff u.side u.mixed u.cold u.log u.patch
  (u.chosen solver)
def shown := (u.reveal solver).result u.book₀
def next := NR15.Marks.replace u.pairs u.labels.1 u.now (u.chosen solver) (u.shown solver).1.1.cut
def signal := widened u.dim u.pairs u.labels.1 u.start u.now (u.chosen solver)
def send := dispatchAt u.dim u.lights u.total u.high u.low u.cutoff u.side
  (u.shown solver).1 (u.shown solver).2 u.rank u.labels (u.signal solver)
def coords := compose u.dim u.trip.data.2.2.2.1 u.trip.data.2.2.2.2
  (u.send solver).order.1 (u.send solver).order.2
def data := ((u.send solver).data,u.coords solver,u.next solver,u.chosen solver)

structure Charge (u : Pop F) (δ : ℝ) (solver : NR53.Recovery.Book.Solver F)
    (C : ℕ) (t : ℝ) : Prop where
  budget : 1 ≤ t
  width : (u.dim:ℝ) ≤ t
  amount : (u.pairs:ℝ) ≤ t
  back : Shipment.Charge u.trip δ t
  preview : Chooser.Charge u.draft δ solver C t
  reveal : ∃ j q len J, Reopen.Deposited (u.reveal solver) j q len J u.side δ t
  dues : Reopen.Due (u.reveal solver) u.book₀ t
  forward : Dispatch.Charge (u.send solver) δ t

end Pop
end NR15.Root.Cargo
