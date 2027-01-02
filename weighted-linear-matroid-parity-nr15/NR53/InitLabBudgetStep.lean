import NR53.InitLabBudgetAt

/-! The scalar message count and the sparse clock test together fit within an extra copy of the registration allowance at the same stop. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.Uncut.Timeline.Track.Incremental
open Finset Front Front.Look Front.Look.ScanEnv Front.Look.ScanEnv.Initial
open Skew Skew.Hubs Wedge Reserve Reserve.Strand Front.Archive.Wide
variable {F X : Type} [Field F] [DecidableEq F]
  {a : Track F} {I : Type*} {T : I → ℝ} {n k i j N : ℕ}
  {s : Front.Archive.Wide.Seed F} {x : Cabinet F}
  {U H : Type} [Fintype U] {D : Family F (Fin a.wide) U}
  {R : Hubs D H} {P : H → FamilyOut F (Fin a.wide)}
  {w : Look R a.start P} {A : PriceIndex} {v : Continuation F}
variable {u : Track.StartCode F} {J : Issuer F} {π : Alarm.Relay.Scan F}
    {γ : Device F} {hist : Mem Alarm.Relay.State} {δ : ℝ} {K C t : ℕ}
    {b : Forward F} {c : BoardCode F}
    {p : Scanner F} {o : Initial.Recorder F} {r : Rates.Program F}
open Front.Pulse.Journal

theorem bill_price (n J dim : ℕ) (d : Alarm.Record) :
    d.1 + Stream.bill n dim d + 1 ≤ 4 * (d.1+1) * unitPrice n J dim := by
  have v : dim+1+logFactor n ≤ unitPrice n J dim := by
    unfold unitPrice explicitRate
    omega
  have e : Stream.bill n dim d ≤ 3*(d.1+1)*unitPrice n J dim :=
    Nat.mul_le_mul (show Stream.count d+1 ≤ 3*(d.1+1) by unfold Stream.count;omega) v
  have b : 0 < unitPrice n J dim := by omega
  have r := Nat.le_mul_of_pos_right (d.1+1) b
  rw [show 4*(d.1+1)*unitPrice n J dim =
    (d.1+1)*unitPrice n J dim + 3*(d.1+1)*unitPrice n J dim by ring]
  omega

theorem budget_step (z : Process F) (j : ℕ) :
    z.budgetAt j ≤
      2 * (43000*((z.record j).1 + ratePairs z.a.wide (z.a.states j) + 1)*
        (logFactor z.a.wide+1)^2*unitPrice z.a.wide z.level z.a.capacity) := by
  rw [Process.budgetAt,two_mul]
  apply Nat.add_le_add_right
  apply le_trans (bill_price ..)
  apply Nat.mul_le_mul_right
  exact (Nat.mul_le_mul (by decide : 4 ≤ 43000)
    (Nat.succ_le_succ (Nat.le_add_right _ _))).trans
      (Nat.le_mul_of_pos_right _ (pow_pos (Nat.succ_pos _) _))

theorem budget_sum (z : Process F) :
    (∑ j ∈ range z.a.stops, z.budgetAt j) ≤
      2 * (43000*((∑ j ∈ range z.a.stops, (z.record j).1) +
        (∑ j ∈ range z.a.stops, ratePairs z.a.wide (z.a.states j)) + z.a.stops)*
          (logFactor z.a.wide+1)^2*unitPrice z.a.wide z.level z.a.capacity) := by
  apply le_trans (sum_le_sum fun j _ => budget_step z j)
  rw [← mul_sum,← sum_mul,← sum_mul,← mul_sum,sum_add_distrib,sum_add_distrib,
    sum_const,card_range,smul_eq_mul,mul_one]

end NR53.Phys.Uncut.Timeline.Track.Incremental
