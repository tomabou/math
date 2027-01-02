import NR53.InitLabPeriodTurnData
import NR53.Raise

/-! Change the temporary singleton prices before applying the common clock increment. Other entries, including the book and the physical stacks, are retained. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Front Phys Ordinary UpperFile Wedge Spin Spin.Deferred Recovery.Extract Substitute.Pool
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {Q : I → ℕ} {N u rank H d r m n : ℕ} {δ : ℝ}
namespace Bound
open Restitch
variable {k K N₀ j₀ : ℕ} {e : Stock.Engine F k δ} {X : Type}

def adjustDepot (z : Depot F) (d : ℕ) (live : Mem Bool) (addr f : Mem ℕ) : Depot F :=
  ((Ordinary.raised z.1.1 d live addr f,z.1.2),z.2)

def Kit.adjust (x : Kit F) (d : ℕ) (live : Mem Bool) (f : Mem ℕ) : Kit F :=
  ((x.tick,adjustDepot x.depot d live x.addr.2.2 f),x.2)

def Turn.adjust (a : Turn F) (f : Mem ℕ) : Turn F :=
  (a.1.adjust a.params.2.1 a.params.2.2.1.2 f,a.2)

end Bound

end NR53.Branched.Rescan.Period
