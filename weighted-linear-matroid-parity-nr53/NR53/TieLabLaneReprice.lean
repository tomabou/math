import NR53.TieLabLaneTask

/-! Prices read the marked weight on every original and private pair. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Outer
open Finset Snapshot Phase Substitute.Pool Packing
open NR53.Interval
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {x : Launch.Task F} {c : Fin x.1.pairs → ℤ}
  {u N M k : ℕ} {δ P R C : ℝ}
open Ordinary Recovery.Extract Renew
open Phys.Uncut
variable {B : Board F} {d : Reader F}

variable (y : Trip F)

theorem Trip.priced : y.array = y.costs := by
  funext i
  have f : y.x.1.2.2 i.val = markedCost y.c ∅ i := congrFun y.scope.starts.work i
  have j : i ∈ y.sight.marks ↔ y.b.1.1 i.val = true := chosen_iff
  unfold Trip.array Trip.charged Trip.costs
  rw [tab_in _ _ i.isLt,f]
  cases p : y.b.1.1 i.val <;> simp [markedCost,workCost,mark,j,p]

theorem Trip.feasible :
    Feasible y.x.1.matrix y.array y.sight.dual y.sight.chosen y.sight.live := by
  rw [y.priced]
  exact y.good.ready.valid

theorem Trip.full :
    Branched.Full y.x.1.matrix y.array y.sight.dual y.sight.chosen y.sight.live y.start.1
      y.start.2.1 y.start.2.2 := by
  rw [y.priced]
  exact y.ready.full

theorem Trip.valid : Window.Valid y.job :=
  ⟨y.x.1.pairs,y.x.2.1,y.x.1.matrix,y.array,y.sight.chosen,y.sight.live,y.sight.dual,
    y.full.ready,y.live⟩

end NR53.Branched.Rescan.Outer
