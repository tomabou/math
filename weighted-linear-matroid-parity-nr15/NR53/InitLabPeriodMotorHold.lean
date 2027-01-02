import NR53.InitLabPeriodMotorStartAgain

/-! After a retry keep the same prices and rebase the prepared snapshot on the restored basis. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
namespace Bound
namespace Motor
open Finset Phase Forest Locations
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {T₀ : I → ℝ} {Q : I → ℕ}
  {d p h i j u : ℕ} {S : Selection d} {J K : Selection p} {A : Mat F d p}
  {s : State} {b : Reply} {X Y : Snapshot d p h} {c : Fin p → ℤ}
open Snapshot Stock.Meter
variable {G : Locations d h (sitesAt s h)} {f : Fin (sitesAt s h) → ℕ}
  {k : Fin (sitesAt s h)}
variable {w : ℕ} {Z : Selection p} {T : Selection d} {E R : Selection p}
  {sig : Stock.Ticket} {b₀ : NR53.Counts}
open Stock NR53.Interval
variable {W : Snapshot d p h} {q B : NR53.Counts} {τ : ℕ}
variable (z : Landing A c u s Y w b sig R T E W q)
include z

theorem Landing.prepared : W.Prepared A c := by
  cases r : b.2.1 with
  | false => rw [z.outcome.short r]; exact z.trial.prepared
  | true =>
    cases p : sig.2.2 with
    | false => exact (z.outcome.finished r p).1.toPrepared
    | true => rw [z.outcome.kept p]; exact z.trial.prepared

theorem Landing.resume (y : b.2.1 = false) :
    Position A c u (s.next b) W (w-b.1) := by
  rw [z.outcome.short y]
  exact z.trial.still y

theorem Landing.retry (p₀ : sig.2.2 = true)
    (f : chargesAt (s.next b) p = markedCost c W.marks) :
    Position A c u (s.next b) W 0 := by
  refine (z.outcome.waiting p₀).position z.prepared f ?_ z.small
  rw [z.live]
  exact (z.trial.retry_live p₀).2

theorem Landing.fresh (v : b.2.1 = true) (p₀ : sig.2.2 = false) :
    (s.next b).moving = true ∧ (s.next b).elapsed = 0 :=
  (z.trial.post.mpr v).fresh (z.trial.flags.retry.trans p₀)

end Motor
end Bound

end NR53.Branched.Rescan.Period
