import NR15.Root.MdFolioClaim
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


abbrev Chooser (F : Type) := Pivot.Card F × Scroller F × Binder F × Mem Bool × Mem ℕ

def chooseAt (N H a b M : ℕ) (g f : Scroller F) (log : Binder F)
    (active : Mem Bool) (flags : Mem ℕ) : Chooser F :=
  ((f,N,H,a,b,M),g,log,active,flags)

namespace Chooser
variable (x : Chooser F)
abbrev held := x.1.1
abbrev total := x.1.2.1
abbrev high := x.1.2.2.1
abbrev low := x.1.2.2.2.1
abbrev cutoff := x.1.2.2.2.2.1
abbrev side := x.1.2.2.2.2.2
abbrev live := x.2.1
abbrev log := x.2.2.1
abbrev active := x.2.2.2.1
abbrev flags := x.2.2.2.2
def ask := decision x.total x.high x.low x.cutoff x.side x.live x.held x.log x.active x.flags
def mark (solver : NR53.Recovery.Book.Solver F) := Thaw.Fast.expose solver x.ask

structure Charge (x : Chooser F) (δ : ℝ) (solver : NR53.Recovery.Book.Solver F) (C : ℕ)
    (t : ℝ) : Prop where
  budget : 1 ≤ t
  width : (x.held.1.width:ℝ) ≤ t
  lower : Filed x.held x.total x.high x.low x.cutoff x.side
  cost : Pivot.budget δ x.total x.high x.side ≤ t
  test : Thaw.Fast.Licensed δ solver C x.ask t

variable (a : ι → Chooser F) (d : 0 < δ) (u : ∀ i, Charge (a i) δ solver C (T i))
include d u

theorem paid_ask : Paid F a (fun i => (a i).ask) T := by
  have b : Budget T := fun i => (u i).budget
  have p := Paid.input (F:=F) (a:=a) (T:=T)
  have f : Fixed F (fun x : Chooser F => x.held.1.width) := by circuit
  have t : Fixed F (fun x : Chooser F × ℕ =>
    if x.1.active x.2 then x.1.held.1.owner x.2 else x.1.flags x.2) := by circuit
  have w := f.payTab (.num 0) t a b (fun i => (u i).width)
  have v := p.fst.seq (Pivot.paid_view d (fun i => (u i).lower) (fun i => (u i).cost))
  have r : Fixed F (fun x : Slip F × Grid F => skin (redraw x)) := by circuit
  have deck := ((p.fst.pair (w.pair p.snd.snd.snd.fst)).pair v).thenFixed r b
  have c : Fixed F (Pivot.copy (F:=F)) := by circuit
  have z := (p.fst.fst.thenFixed c b).seq (Needles.paid_stock _
    (fun i => ((u i).lower.cost δ).trans (u i).cost))
  have l : Fixed F (fun x : Chooser F => Binder.desk x.log x.live.1.owner x.live.1.board) := by
    circuit
  exact (deck.pair z).pair (l.paid a b)

theorem paid : Paid F a (fun i => (a i).mark solver) T :=
  (paid_ask a d u).seq (Thaw.Fast.paid_expose _ d (fun i => (u i).test))

end Chooser
end NR15.Root.Cargo
