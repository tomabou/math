import NR53.BundleScanBudget

/-! The initial reserve only uses the size of the layer, the number of axes, and the input block size. -/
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
variable {α κ α' : ℕ} {g : OrderTree.Log.Book}
open Reserve.Panel
variable {s : Pause F} {d₀ : Delayed.Desk F w.peel.Tops (Fin n)} {T : Finset ℕ}
  {q : Reserve.Index} {a : c.Place} {t₄ e₄ j₄ m₄ : ℕ}

def openingBudget (x : Cabinet F) (n β : ℕ) :=
  (β+1)^2 * (1784*Phys.Reader.Collect.mass n (Phys.Roll.layer x) +
    (17020+544*logFactor n)*((x.1.1.1.1.1.2+1)*(n+1)))

theorem fund_initial (w : Look R x P) (β : ℕ) (ρ : Fin n → ℕ) :
    fund w β ρ ≤ openingBudget x n β := by
  let a := (x.1.1.1.1.1.2+1)*(n+1)
  have ka : n ≤ a := (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have l : w.lightFund ≤ logFactor n * (2*a) := w.light_start.trans_eq (by unfold a;ring)
  have t : w.testFund ρ ≤ 6*a := (w.testFund_le ρ).trans_eq (by unfold a;ring)
  have r : w.rankFund ≤ 12*a := w.rank_fund_le.trans_eq (by unfold a;ring)
  have d := w.due_sum_bound
  have h : 48*n+(272*w.lightFund+892*w.gateFund ρ+4*w.testFund ρ) ≤
      1784*Phys.Reader.Collect.mass n (Phys.Roll.layer x)+(17020+544*logFactor n)*a := by
    unfold gateFund
    rw [Nat.add_mul]
    rw [show 544*logFactor n*a = 272*(logFactor n*(2*a)) by ring]
    omega
  have b := Nat.mul_le_mul_left ((β+1)^2) h
  rw [Nat.mul_add _ (48*n)] at b
  unfold fund funds openingBudget
  apply le_trans _ b
  exact Nat.add_le_add_right ((Nat.mul_le_mul_left 2 (w.coldFee_le β)).trans_eq (by ring)) _

end NR53.Front.Look.ScanEnv
