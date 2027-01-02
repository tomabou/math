import NR53.LapwingCartInput
import NR53.InitLabPeriodStrideRearmed

/-! Retain the clock bound even when the terminal search does not start a new interval. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Outer.MiddleRun.Quiet
open Finset Snapshot Phase Substitute.Pool Packing
open NR53.Interval Period Period.Bound
open Wedge Wedge.Spin Spin.Deferred
open scoped Classical symmDiff
open Renew Ledger.Restore
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {δ : ℝ} {E k : ℕ} {a : Visit F} {e : Stock.Engine F k δ}
  {D : Selection a.1.x.1.pairs} {l : Ordinary.Answer} {B : Ledger.Restore.Input F}
open Ledger.Restore.Pricing
variable {j : Job a e}

open Ledger.Masks
variable {solver : Code F (Blocks.Task F) IDs}

private theorem bound_chosen (x : Turn F) (f : Mem ℕ) (w u : ℕ)
    (s : x.scale = u) (h : x.kit.tick < u^2+2) :
    (x.runChosen f w).kit.tick < u^2+2 := by
  rw [Turn.spent_time,Turn.steps,s]
  omega

private theorem bound_continued (x : Turn F) (e : Stock.Engine F k δ) (f : Mem ℕ) (w u : ℕ)
    (s : x.scale = u) (h : x.kit.tick < u^2+2) :
    (x.afterCall e f w).kit.tick < u^2+2 := by
  have y := bound_chosen x f w u s h
  simp only [Turn.afterCall]
  split
  · rw [Turn.rearmed_tick]
    exact y
  exact y

theorem Job.time_left (j : Job a e) : j.y.turnAt.kit.tick < a.1.u^2+2 := by
  obtain ⟨b,n,_,_,g,_,start,finish,_⟩ := j.trip.trace
  have clock (i : ℕ) (l : i ≤ n) : (b i).turn.kit.tick < a.1.u^2+2 := by
    induction i with
    | zero => rw [start,j.zero]; omega
    | succ i ih =>
      have r : (b (i+1)).turn = (b i).turn.afterCall e (b i).motor.feesAt (b i).width :=
        g.trace.next i l
      rw [r]
      exact bound_continued _ _ _ _ _ (b i).scale (ih (by omega))
  apply bound_chosen j.y.turn j.y.motor.feesAt j.y.width _ j.y.scale
  rw [← finish]
  exact clock n le_rfl

theorem Job.panel_clock (j : Job a e) :
    j.panel.span = a.1.u^2 ∧ j.panel.elapsed < j.panel.span+2 := by
  have s : (j.y.turnAt.reversal e).scale = a.1.u := j.cert.call.scale
  have d : j.panel.span = a.1.u^2 := congrArg (· ^ 2) s
  refine ⟨d,?_⟩
  rw [d]
  exact j.time_left

end NR53.Branched.Rescan.Outer.MiddleRun.Quiet
