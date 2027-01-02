import NR15.Tier.VeClean
import NR15.Tier.VeShell
import NR15.Tier.NarrowExpose
import NR53.DrainSource
/-! The erased frame needs only the physical window in addition
to the address metadata already present in the digit frame. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Market
open NR53 NR53.Phys NR53.Wedge NR53.Wedge.Recover NR53.Branched
open NR53.Front Finset Matrix NR53.Skew NR53.Skew.Hubs Classical
open NR15.Root.Tags NR15.Tier.Deal NR15.Digit
open NR15.Tier.Wire.Reader (Image run cabinet)
variable {F : Type} [Field F] [DecidableEq F] {σ : ℝ}

namespace Narrow
variable (a : Narrow F) (α : Passes F σ) (β : SignedTerminal.Solver α)
def liteBook : Book F := (a.d.book.1,a.d.book.2.1,a.d.book.2.2.1,Mini.blank a.X)
def liteMemo : Packet F :=
  ((a.n,Digit.height a.d.x),a.liteBook,census a.d.t.pairs a.liteBook,reverse a.d.t.pairs a.liteBook)
def journal : Vault F :=
  (a.liteMemo.1,a.liteBook,a.liteMemo.2.2.1,a.liteMemo.2.2.2,tab Deal.seed a.n (a.cell α β))
def basic : Request F := (a.d.t.array,Digit.bare a.d.x)
end Narrow

structure Sight (F : Type) [Field F] [DecidableEq F] extends Narrow F where
  win : Grid F
  valid : Window.Stored (warehouse d.x) win

namespace Sight
variable (a : Sight F) (α : Passes F σ) (β : SignedTerminal.Solver α)
abbrev n := a.d.n
abbrev source := a.basic
abbrev request := ((a.basic,a.win),a.gate)
abbrev record := (a.liteMemo,a.gate,Mini.page a.X a.win)
abbrev pay (a : Sight F) := a.bill α β

theorem budget : Budget (pay α β) := (Narrow.budget α β).pull toNarrow

theorem full : Fold.Full a.n a.X (Fold.Wave.survey a.X a.win) := by
  have e := a.valid.grid
  rw [show Window.axes (warehouse a.d.x) = a.n from a.d.q.filed.length] at e
  exact Fold.Wave.clean_full (x:=a.d.startAt) (a₀:=(warehouse a.d.x).1.2) a.d.sound
    a.d.c.stack (a.d.q.raw a.d.c) e
    (fun i => a.d.sums i.val (i.isLt.trans_eq a.d.q.filed.length.symm))

end Sight
end NR15.Tier.Market
