import FastLDMI.Audit.DigitSteps.Unique
import FastLDMI.Global.Concrete.NoPacking

/-! # Operational observations of the weight-scaling driver -/

namespace FastLDMI.Scaling.DigitSteps
set_option maxHeartbeats 155000

variable {A B C : Type} {m : Nat}


open Driver
variable {X S : Type} {P : Routines X S m} {n W t : Nat} {x : X} {c : Fin m → Int} {y : S}

theorem driver_iff (P : Routines X S m) (a : Arg X m) (y : S) (t : Nat) :
    solve P a y t ↔ ∃ l, execute (program P) a y l ∧ ticks l = t :=
  script_iff (program P) a y t

/-- Checked and ordinary digit schedules have exactly the same observations,
including the times of all nested calls, for any finite run. -/
theorem checked_iff (hn : 0 < n) (hc : ∀ i, (c i).natAbs ≤ sourceBound n W) :
    Shield.checked n W c P (x,n,c) y t ↔
      ∃ l, execute (program P) (x,n,c) y l ∧ ticks l = t :=
  (Shield.exact_run hn hc).symm.trans (driver_iff P _ _ _)

end FastLDMI.Scaling.DigitSteps
