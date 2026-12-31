import NR53.OrioleAdvance
import NR53.BundleScanInitial

/-! Bound the initial credit by the number of stored representatives, without assuming a bound on the number of future stops. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look.ScanEnv
open Finset Reserve Alarm OrderTree Reserve.Splice Reserve.Bundle Reserve.Head
open Skew Skew.Hubs Wedge Skew.Hubs.Delayed Scope
open Stages Phys Phys.Bands Activity Pilot
variable {F X : Type} [Field F] [DecidableEq F] {n : ℕ} {U H : Type} [Fintype U]
  {D : Family F (Fin n) U} {R : Hubs D H} {x : Cabinet F} {P : H → FamilyOut F (Fin n)}
  {w : Look R x P} {c : w.ScanEnv} {u v z : c.Place} {i : Fin n} {K C k t τ b e l j r m : ℕ}
open Skew.Hubs.EndTime Wedge.Ladder Reserve.Recall Skew.Hubs.Guide Classical
open Phys.Uncut Phys.Reader.Collect Reserve.Borders
variable {ds : List Alarm.Record} {d₈ : Alarm.Record} {ρ₀ : Fin n → ℕ}
  {level₀ steps₀ dim₀ D₆ : ℕ} {base₀ : Mem ℕ} {T₀ : Finset ℕ}
  {v₇ : Continuation F} {al : Alert F} {x₀ : Cabinet F}
  {alerts : Mem (Alert F)} {p₀ : ScanPlan} {a₀ : Mem (Continuation F)}

def dueCap (x : Cabinet F) (n : ℕ) := 2*mass n (Phys.Roll.layer x) + n

def axisCap (x : Cabinet F) (n : ℕ) :=
  let m := x.1.1.1.1.1.2
  80*((m+1)*(n+1)) + 4*mass n (Phys.Roll.layer x) +
    n*Nat.log 2 n + 3*dueCap x n + n*(16*m+16)

theorem axis_cap (w : Look R x P) : axisReserve w ≤ axisCap x n := by
  have e := w.edit_ceiling
  unfold editFuel at e
  have u : w.openFuel ≤
      80*((x.1.1.1.1.1.2+1)*(n+1)) + 4*mass n (Phys.Roll.layer x) := by omega
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add u (depthSum_le w))
    (Nat.mul_le_mul_left _ w.due_sum_bound)) (Nat.sub_le ..)

def shelfCap (x : Cabinet F) (n : ℕ) :=
  dueCap x n * prompt n x.1.1.1.1.1.2 + n*Nat.log 2 n

theorem stock_cap (w : Look R x P) : stock w ≤ shelfCap x n :=
  (stock_initial w).trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ w.due_sum_bound) _)

def memoCap (x : Cabinet F) (n β S : ℕ) :=
  openingBudget x n β*S + 3*(axisCap x n*S + dueCap x n*S)

theorem memo_cap (w : Look R x P) (ρ : Fin n → ℕ) (β S : ℕ) :
    patchCredit w β S ρ ≤ memoCap x n β S :=
  Nat.add_le_add (Nat.mul_le_mul_right _ (fund_initial w β ρ))
    (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_right _ (axis_cap w))
      (Nat.mul_le_mul_right _ w.due_sum_bound)))

/-! Initial reserve for the whole state, including unused insert potential. All bounds depend on the initial counts and the chosen level. -/
namespace Scanner
variable (p : Scanner F)

def initialCost (x : Cabinet F) (n J dim prepaid : ℕ) :=
  let β := logFactor n
  let S := unitPrice n J dim
  let u := dueCap x n*S
  p.C*(prepaid + (openingBudget x n β + dueCap x n)*S) +
    p.M*u + p.A*axisCap x n + p.B*shelfCap x n +
    (p.D₁*u + p.E*memoCap x n β S)

theorem reserve_le (w : Look R x P) (J dim : ℕ) (ρ : Fin n → ℕ)
    (a : prepay J T₀ ≤ t) :
    p.reserveAt w J dim ρ T₀ ≤ p.initialCost x n J dim t := by
  let S := unitPrice n J dim
  have d : w.dueSum*S ≤ dueCap x n*S := Nat.mul_le_mul_right _ w.due_sum_bound
  have z : storage w (logFactor n) J S ρ T₀ ≤
      t+(openingBudget x n (logFactor n) + dueCap x n)*S :=
    Nat.add_le_add a (Nat.mul_le_mul_right _
      (Nat.add_le_add (fund_initial w _ ρ) w.due_sum_bound))
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.mul_le_mul_left _ z) (Nat.mul_le_mul_left _ d))
    (Nat.mul_le_mul_left _ (axis_cap w))) (Nat.mul_le_mul_left _ (stock_cap w)))
    (Nat.add_le_add (Nat.mul_le_mul_left _ d) (Nat.mul_le_mul_left _ (memo_cap w ρ _ _)))

end Scanner

end NR53.Front.Look.ScanEnv
