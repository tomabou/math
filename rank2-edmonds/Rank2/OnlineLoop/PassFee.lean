import Rank2.OnlineLoop.PassContract
import Rank2.OnlineLoop.Fuel

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
namespace Rank2.OnlineLoop
open Online Forest Forest.Epoch Forest.Epoch.Loop UniformForest UniformForest.Interior
open OnlinePhase
variable {d m n p c t q v w b k : ℕ} {f : Rates} {T : Assets f d m p} {j : Design m n p}
open OnlineSchedule OnlineAssets
variable {s : Lane m p} {N : ℕ} {A : Wire}

open Movement UniformDense

theorem amount (m t : ℕ) : passFee m t 16 ≤ (1000000000)*(t+1)*per m := by
  simp only [passFee,pursueFee,attemptFee,Movement.rate,departFee,routeFee,ride,nav,due,
    weighCost,issueCost,Inspect.budget,Inspect.charge,Inspect.extra,Inspect.cost,Inspect.fee,
    Inspect.Files.size,OnlineBristle.toll,Lists.fee,Lists.tax,Lists.shortW,Lists.columnW,
    Binder.fare,Binder.allowance,Binder.bag,Book.budget,Crate.budget,searchCost,
    Balanced.fee,Protect.stageW,Protect.archivePrice,Protect.price,
    Inbox.postage,Catalog.charge,Slots.buildW,Queue.Layout.allowance,Queue.charge,
    Navigation.charge,Navigation.ladderW,fillW,
    OnlineRetry.budget,OnlineRetry.total,OnlineRetry.grant,OnlineRetry.charge,OnlineRetry.turning,
    Rates.fuel,tests,levels,width,OnlineLocal.price,OnlineLocal.Sparse.levels]
  ring_nf
  have h₀ := per_pos m
  have hq : Nat.log 2 (1+m) ≤ span m := by
    rw [Nat.add_comm]
    unfold OnlinePhase.span limit
    omega
  have h₁ : m * Nat.log 2 (1+m) ≤ per m := (Nat.mul_le_mul (Nat.le_succ m) hq).trans
    (by simpa only [pow_one] using per_pow m (k:=1) (by decide))
  have h₂ : m * Nat.log 2 (1+m)^2 ≤ per m :=
    (Nat.mul_le_mul (Nat.le_succ m) (Nat.pow_le_pow_left hq 2)).trans
      (per_pow m (k:=2) (by decide))
  have h₃ : m*t ≤ t*per m := by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  have h₄ : m * limit m ≤ per m :=
    (Nat.mul_le_mul (Nat.le_succ m) (limit_mono (Nat.le_succ m))).trans
      (by simpa only [pow_one,OnlinePhase.span] using per_pow m (k:=1) (by decide))
  have h₅ : Nat.log 2 (1+m) ≤ per m := (Nat.log_le_self ..).trans (by omega)
  have h₆ : Nat.log 2 (1+m)*t ≤ t*per m := by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left _ h₅
  have h₇ : Nat.log 2 (1+m)^2 ≤ per m :=
    (Nat.pow_le_pow_left hq 2).trans ((Nat.le_mul_of_pos_left _
      (show 0 < m+1 by omega)).trans (per_pow m (k:=2) (by decide)))
  have h₈ := Nat.log_le_self 2 (2+m)
  have h₉ := Nat.le_mul_of_pos_right t (show 0 < per m by omega)
  omega

end Rank2.OnlineLoop
