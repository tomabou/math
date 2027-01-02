import NR53.InitLabPeriodTurnFinal

/-! Use the carried tick and block parameter to compute the exact number of width units. -/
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

namespace Turn
variable {a : Turn F} {x : I → Turn F}
  {M j H₀ N₁ R₀ : I → ℕ}

variable {w z i : ℕ}

def countAt (y : Demand F) : ℕ :=
  let u := y.1.2.2.1.2.2.2.1
  min y.2 ((u^2 - y.1.1.1.1.1 + 1) / 2)

theorem fixed_count : Fixed F (countAt (F:=F)) := by
  have d := Fixed.var (F:=F) (X:=Demand F)
  have u := d.fst.snd.snd.fst.snd.snd.snd.fst
  have y := (((u.times u).dec d.fst.fst.fst.fst.fst).inc (.num 1)).quot (.num 2)
  refine ((d.snd.lt y).by_test d.snd y).congr ?_
  intro a
  rw [countAt]
  rw [pow_two]
  split <;> omega

def unitWork (u N : ℕ) := (u:ℝ)^12*N
def movement (a : Turn F) (w N : ℕ) := ((a.steps w:ℝ)+1)*unitWork a.scale N

end Turn
end Bound

end NR53.Branched.Rescan.Period
