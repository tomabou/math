import NR53.InitLabPeriodDualReentry
import NR53.InitLabPeriodDualEntry
import NR53.WagtailSwitchApply
import NR53.WideLabLedgerWave
import NR53.WagtailRenameBoth
import NR53.InitLabPeriodAfterUpdate
import NR53.InitLabPeriodCurrentLengths

/-! The reverse step takes the ordinary report, the continuing record, a lower ledger and the maximum stack depth. Only the thin version of the report is furnished to the code. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Front Phys Ordinary UpperFile Wedge Spin Spin.Deferred Recovery.Extract Substitute.Pool
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {Q : I → ℕ} {N u rank H d r m n : ℕ} {δ : ℝ}
namespace Bound

abbrev Reversal (F : Type) :=
  (((Stock.Cargo F × Answer × ℕ) × Bool × Bool × Bool) × Kit F × Ledger.Log F × ℕ)

namespace Reversal
variable (a : Reversal F)

abbrev cargo := a.1.1.1
abbrev answer := a.1.1.2.1
abbrev kit := a.2.1
abbrev log := a.2.2.1
abbrev limit := a.2.2.2
abbrev width := a.cargo.1.1.1
abbrev pairs := a.cargo.1.1.2
abbrev rows := a.cargo.1.2.1
abbrev scale := a.cargo.1.2.2

def labels := Restart.keepBoth a.width a.pairs a.rows a.kit.addr
  a.kit.depot.1.1.1.2.1 a.answer.2
def lengths := currentLengths a.width a.kit.sheet
def live := (chosen a.rows a.answer.2).card

def input :=
  (((a.cargo.fromCabinet,a.1.1.2),a.1.2),a.kit.render,a.log,a.limit)

def addresses := a.cargo.launch.updateAt a.labels

def book := Ledger.order a.log a.addresses a.cargo.launch.answer

def forward := Stock.Cargo.nextAt a.cargo a.labels a.lengths

def next := afterUpdate a.cargo.launch a.labels a.lengths
  a.pairs a.limit (a.scale^2) a.kit.tick

def result :=
  ((if 0 < a.live then a.next.readyKit.render else a.kit.render),
    a.book.run,a.addresses,a.answer,a.live,a.forward)

end Reversal
end Bound

end NR53.Branched.Rescan.Period
