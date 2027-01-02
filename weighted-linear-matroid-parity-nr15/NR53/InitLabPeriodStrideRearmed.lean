import NR53.InitLabPeriodStrideCount
import NR53.TieLabStockSupply
import NR53.InitLabPeriodRegisterPrice
import NR53.InitLabPeriodPacedStock

/-! The original slot directory and its lookup tariff persist during the common movement. -/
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

section

namespace Turn
variable {a : Turn F} {x : I → Turn F}
  {M j H₀ N₁ R₀ : I → ℕ}

variable {w z i : ℕ}

def Primed (a : Turn F) (M : ℕ) :=
  Stock.Library a.scale M a.1.stock a.1.saved

theorem Primed.library (v : Primed a N) :
    Stock.Library a.scale N a.1.stock a.1.saved := v

theorem Primed.rest (v : Primed a N) : Primed a.rested N := v

theorem Primed.larger (v : Primed a N) (f : N ≤ N₀) : Primed a N₀ := by
  have p := v.library
  refine ⟨p.fits,p.pages,p.book.trans ?_,p.tariff.trans ?_⟩
  · have x := logFactor_mono f
    gcongr
  exact Nat.mul_le_mul_left _ (logFactor_mono f)

end Turn

def Reentry.logical (w : Reentry F) : Kit F :=
  ((w.elapsed,w.nextDepot),w.stock,w.saved,w.addr,w.file.table)

theorem Reentry.library {w : Reentry F} (g : w.Unpacked) (p : w.Size u N N₀) :
    Stock.Library u N₀ w.stock w.saved :=
  ⟨g.saved,w.pages,p.book,p.tariff⟩

end

/-! An actual reversal replaces the archive and answer, while the current elapsed time stays unchanged. -/
namespace Turn
variable {a : Turn F} {x : I → Turn F}
  {M j H₀ N₁ R₀ : I → ℕ}
variable {w z i : ℕ}

def rearmed (a : Turn F) (e : Stock.Engine F k δ) : Turn F :=
  ((a.reversal e).next.logical,a.settings,
    (a.params.1,a.params.2.1,(a.reversal e).answer,a.params.2.2.2),(a.reversal e).book.run)

theorem rearmed_tick (a : Turn F) (e : Stock.Engine F k δ) :
    (a.rearmed e).kit.tick = a.kit.tick := rfl

theorem rearmed_primed (q : Reversal.Valid (a.reversal e) rank H N)
    (b : 0 < (a.reversal e).live) (l : 200*N ≤ N₀) :
    Primed (a.rearmed e) N₀ := by
  obtain ⟨x,p⟩ := q.kit b
  exact Primed.larger (a:=a.rearmed e) (Reentry.library x p) l

end Turn

end Bound

end NR53.Branched.Rescan.Period
