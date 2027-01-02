import NR53.InitLabPeriodDualKit
import NR53.InitLabPeriodReverseData
import NR53.TieLabStockTicketRun

/-! The four values for the next ticket computation are projections and fixed-size header operations only. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
section
open Front Phys Restitch Ordinary Recovery.Extract Substitute.Pool
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {ι : Type*} {T : ι → ℝ} {Q : ι → ℕ}
  {m n H N d D t rank : ℕ}
  {y : Cabinet F} {z : Depot F} {b : Addr}
namespace Bound

abbrev ProgramParams := ℕ × ℕ × Answer × ℕ × ℕ × Bool
abbrev ProgramInput (F : Type) :=
  (Stock.Launch F × Slim.Start F) × Cabinet F × Stock.Context F

def prepare (a : Exchange F) (p : ProgramParams) : ProgramInput F :=
  let k := a.1
  (((Stock.start k.stock k.sheet p.1 p.2.1 p.2.2.1 k.addr.2.2 p.2.2.2).noBook,k.saved),
    a.2.2.1,a.2.1)

theorem fixed_prepare : Fixed F (fun u : Exchange F × ProgramParams => prepare u.1 u.2) := by
  let a := Fixed.var (F:=F) (X:=Exchange F × ProgramParams)
  let k := a.fst.fst
  have w := (k.fst.snd.pair (.num 0)).seq Branched.fixed_start
  have l := (((k.snd.fst.pair w).pair a.snd.fst).pair
    ((a.snd.snd.fst.pair (a.snd.snd.snd.fst.pair k.snd.snd.snd.fst.snd.snd)).pair
      a.snd.snd.snd.snd))
  exact ((Stock.Launch.fixed_noBook l).pair k.snd.snd.fst).pair
    (a.fst.snd.snd.fst.pair a.fst.snd.fst)

end Bound
end

/-! Values carried by a period call. The physical input omits the old book and the full coefficient stacks. -/
section
open Front Phys Ordinary UpperFile Wedge Spin Spin.Deferred Recovery.Extract Substitute.Pool
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {Q : I → ℕ} {N u rank H d r m n : ℕ} {δ : ℝ}
namespace Bound
open Restitch
variable {k K N₀ j₀ : ℕ} {e : Stock.Engine F k δ} {X : Type}

abbrev Turn (F : Type) := Kit F × Settings × ProgramParams × Ledger.Log F

namespace Turn
variable (a : Turn F)

abbrev settings := a.2.1
abbrev params := a.2.2.1
abbrev book := a.2.2.2

def kit : Kit F := Kit.package a.1.tick a.1.depot a.1.stock a.1.saved a.1.addr a.1.table
def source := (a.kit.render,a.2)
def scale := a.params.2.2.2.1
def launch := Stock.start a.1.stock a.kit.sheet a.params.1 a.params.2.1 a.params.2.2.1
  a.kit.addr.2.2 a.params.2.2.2
def request := Packing.dispatch (Stock.order a.launch)
def cost (k : ℕ) (δ : ℝ) (M j : ℕ) := Stock.searchCost k δ M j a.request
def charges (e : Stock.Engine F k δ) := e.flags a.settings a.launch

def reversal (e : Stock.Engine F k δ) : Reversal F :=
  (((e.delivery a.launch a.kit.render.2.1,(e.report a.launch).2,e.distance a.launch),
    a.charges e),a.kit,a.book,a.params.1)

def seen (e : Stock.Engine F k δ) := (a.source,(a.reversal e).input)
def drop (e : Stock.Engine F k δ) := (a.charges e).1
def rested : Turn F := (a.1.next,a.2)

theorem drop_iff (e : Stock.Engine F k δ) :
    a.drop e = true ↔ (chosen a.settings.1.1 (e.report a.launch).2.2).card <
      (chosen a.settings.1.1 a.params.2.2.1.2).card := Stock.moving_iff

end Turn

end Bound
end

end NR53.Branched.Rescan.Period
