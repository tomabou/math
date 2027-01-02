import NR15.Root.HighPoint

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 NR53.Branched Finset NR15.Tier NR15.Tier.Market NR15.Digit NR15.Flag.Aux.Epoch
open scoped Classical

variable {F : Type} [Field F] [DecidableEq F] {c : ℕ} {δ : ℝ} {k l b : ℕ}

def CanPivot (F : Type) [Field F] [DecidableEq F] (δ : ℝ) (c b : ℕ) :=
  ∃ k l : ℕ, ∃ (Y : Type) (m : ∀ x : Attempt F c, Move x.v Y),
    (∀ x : Attempt F c, x.Success (m x)) ∧ Performs Attempt.v Attempt.input m δ k l b Attempt.count

theorem stage_exact (x : Attempt F c) {Y : Type} {m : Move x.v Y}
    (h : x.Success m) :
    let z := x.v.t.read x.v.x
    let z' := x.v.t.read m.w.x
    Root.Capped x.v.t.array.matrix (markedCost x.v.t.charge z.chosen) z.dual
      z.chosen z.live z'.chosen z'.live x.g x.o.1 := by
  dsimp only
  rw [h.chosen,h.live]
  exact x.v.marked.truth x.correct

namespace Body

theorem Valid.restart {v : Body F} (a : v.Valid c) :
    Restart.Short (warehouse v.x) (1 * Rounds.increment (Study.span v.t)) := short a.fresh

theorem Valid.fee {v : Body F} (a : v.Valid c) : 0 ≤ v.credit δ k := by
  unfold credit NR15.Flag.Aux.Epoch.unit
  positivity

end Body

end NR15.Root.High
