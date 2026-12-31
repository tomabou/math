import NR53.TieLabFinalServe
import NR53.InitLabPeriodExitProgram

/-! Verify every input bound required by the range directory after physical restoration. -/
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

section
variable {j : Job a e}

theorem Return.raw (h : Return j D l B) (cuts : B.2.2.1.cuts.1 ≤ 256*a.1.u^12) :
    ExitFile.Raw (a.2.val.setting,l,B.result) 256 a.1.N := by
  have q := a.1.mid.scope
  refine ⟨h.granted.good,q.positive,q.total,?_,?_,?_,cuts⟩
  · have x := h.granted.height_bound h.valid
    have y := q.reserve
    change B.result.1.1.rows ≤ a.1.u^12
    omega
  · exact h.granted.width.trans (by have := h.span;omega)
  · exact h.granted.count.trans_le
      (h.log.trans (Nat.mul_le_mul_right _ (by omega)))

end

/-! The opening reserve includes every terminal lookup. -/
theorem closing_cost (d : 0 < δ) (a : Visit F) :
    ExitFile.work a.1.u a.1.N ≤ due δ a := by
  let u := a.1.u
  let n := a.1.N
  have p : 0 < u := a.1.mid.scope.positive
  have x : (1:ℝ) ≤ ((u^12:ℕ):ℝ)^δ :=
    Real.one_le_rpow (Nat.one_le_cast.mpr (pow_pos p _)) d.le
  have y : (u:ℝ)^12 ≤ (u:ℝ)^15 :=
    pow_le_pow_right₀ (Nat.one_le_cast.mpr p) (by decide)
  have l : (logFactor n:ℝ) ≤ (logFactor (200*n):ℝ)^2 :=
    (Nat.cast_le.mpr (logFactor_mono (by omega : n ≤ 200*n))).trans
      (le_self_pow₀ (Nat.one_le_cast.mpr (logFactor_pos _)) (by decide))
  refine le_trans ?_ (restoration_price δ u n)
  change ((u^12:ℕ):ℝ)*n*logFactor n ≤
    (n:ℝ)*((u^12:ℕ):ℝ)^δ*(u:ℝ)^15*(logFactor (200*n):ℝ)^2
  rw [Nat.cast_pow,mul_comm ((u:ℝ)^12)]
  rw [Nat.cast_pow] at x
  exact mul_le_mul (mul_le_mul (le_mul_of_one_le_right (Nat.cast_nonneg _) x)
    y (by positivity) (by positivity)) l (by positivity) (by positivity)

end NR53.Branched.Rescan.Outer.MiddleRun.Quiet
