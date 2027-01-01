import FastLDMI.Audit.OverlaySteps.Whole
import FastLDMI.HI.Code.Search

/-! Locate the exact initializer and update costs in their parents. -/
namespace FastLDMI.Audit.OverlaySteps
open HI HI.Code LDMI Format
variable {T I R : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
  [Fintype T] [Fintype I] [Fintype R] (z : Schedule T I R) (K : Type) [Field K] [DecidableEq K]
set_option maxHeartbeats 900000
set_option maxRecDepth 8192

local notation "W" => V T I R
local notation "J" => direct W
local notation "E" => border W K
local notation "D" => remove W K

theorem boot_in_solve (A : Mat (Axes T I) K) (tmp : W → W → K) (stale : W → ℕ) :
    (boot z K A tmp stale).time ≤ (HI.Code.solve z K).time A := by
  apply (paid_start z K A tmp stale).trans
  simp only [HI.Code.solve,HI.Code.execute,Plan.fit,Plan.cap,Plan.cast,Plan.seq,Plan.first,
    Plan.pair,id_eq]
  omega

theorem open_child (x : Birth T I R K) :
    (insertMatrix z K).time (newMatrix K x) ≤ (openPlan z K).time x := by
  simp only [openPlan,Plan.fit,Plan.cap,Plan.cast,Plan.seq,Plan.pair,newMatrix,id_eq,
    bud,tip]
  omega

theorem tie_child (x : Binding T I R K) :
    (insertMatrix z K).time (ties K x) ≤ (tiePlan z K).time x := by
  simp only [tiePlan,Plan.fit,Plan.cap,Plan.cast,Plan.seq,Plan.pair,ties,id_eq,
    bud,tip]
  omega

theorem insert_in_open (x : Birth T I R K) (y : (E).rep)
    (phys : (E).view y = newMatrix K x) (live : ∀ i, y.1.stamp i ≤ y.1.clock)
    (h : Work W K) :
    (startInsert z K y h).time ≤ (openPlan z K).time x := by
  rw [(insert_exact z K y h live).2,phys]
  exact open_child ..

theorem insert_in_tie (x : Binding T I R K) (y : (E).rep)
    (phys : (E).view y = ties K x) (live : ∀ i, y.1.stamp i ≤ y.1.clock)
    (h : Work W K) :
    (startInsert z K y h).time ≤ (tiePlan z K).time x := by
  rw [(insert_exact z K y h live).2,phys]
  exact tie_child ..

end FastLDMI.Audit.OverlaySteps
