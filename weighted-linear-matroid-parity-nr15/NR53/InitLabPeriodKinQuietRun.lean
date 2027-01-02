import NR53.InitLabPeriodKinQuietStart

/-! One uniform program starts and runs the inner trajectory on each quiet desk. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Outer.MiddleRun
open Finset Snapshot Phase Substitute.Pool Packing
open NR53.Interval Period Period.Bound
open Wedge Wedge.Spin Spin.Deferred
open scoped Classical symmDiff
open Renew
namespace Quiet
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {i : Call F} {s : Frame i} {a : Visit F}
  {δ : ℝ} {k : ℕ} {e : Stock.Engine F k δ}

variable {v : I → Visit F}

set_option maxHeartbeats 1600000 in
theorem program (d : 0 < δ) (de : δ ≤ 1/2) (j : ∀ i, Job (v i) e) :
    Paced F (fun i => (v i).2.val.desk) (fun i => (j i).y.terminal e)
      (fun i => (j i).B + due δ (v i)) (fun i => delay (v i)) := by
  have b (i : I) : 0 ≤ (j i).B := zero_le_one.trans (j i).trip.funds
  have p (i : I) : 0 ≤ due δ (v i) := zero_le_one.trans (allocations d (v i).1).1
  have t : Paced F (fun i => (j i).x.entry) (fun i => (j i).y.terminal e)
      (fun i => (j i).B) (fun i => delay (v i)) :=
    Kin.Trip.program (n':=fun i => ambient (v i)) (o':=fun i => (j i).o)
      (x':=fun i => (j i).x) (y':=fun i => (j i).y) (B:=fun i => (j i).B)
      d de (fun i => (j i).trip)
  exact ((start d de j).mono (fun i => le_add_of_nonneg_left (b i))).seq
    (t.mono (fun i => le_add_of_nonneg_right (p i)))

theorem run (e : Stock.Engine F k δ) (kp : 32 ≤ k) (d : 0 < δ) (de : δ ≤ 1/2)
    (v : I → Visit F) (h : ∀ i, (v i).2.val.probe = false) :
    ∃ j : ∀ i, Job (v i) e,
      Paced F (fun i => (v i).2.val.desk) (fun i => (j i).y.terminal e)
        (fun i => (j i).B + due δ (v i)) (fun i => delay (v i)) := by
  let j i := Classical.choice (available (v i) e kp d (h i))
  exact ⟨j,program d de j⟩

end Quiet

end NR53.Branched.Rescan.Outer.MiddleRun
