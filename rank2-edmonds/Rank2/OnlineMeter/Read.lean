import Rank2.OnlineMeter.Quiet
import Rank2.OnlineRetry.Ticket

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineMeter
open Online Online.Ordinal
open Forest Forest.Epoch UniformForest UniformForest.Queue
open UniformDense (Post)
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable {s t p r v : ℕ} {Y : Memory m p} {S : Lane m p} {e : Departure S} {D : Swing e}


open Forest.BudgetCode Forest.Bfs.Device
variable {K : Type} [Field K] [DecidableEq K] {h : K → ℕ} {x : A K} 

open OnlineRetry

theorem decode (h : K → ℕ) (x : A K) (t k lo : ℕ)
    (hl : lo ≤ t) (hu : t < lo+2^k) :
    Sends h (A:=Both A Index) (x,t) (readNat .snd k lo) t (x,t) := by
  induction k generalizing lo with
  | zero =>
    have he : t = lo := by simp at hu;omega
    subst lo
    rw [readNat]
    exact .label
  | succ k ih =>
    rw [readNat]
    apply Sends.branch rfl
    change Sends h _ (if decide (lo+2^k ≤ t) then _ else _) _ _
    rw [pow_succ] at hu
    split
    · next hv => exact ih _ (of_decide_eq_true hv) (by omega)
    next hv =>
      simp only [decide_eq_true_eq,not_le] at hv
      exact ih _ hl hv

theorem readTrace (h : K → ℕ) (x : A K) (t : ℕ) (hb : b ≤ width m) :
    Sends h (A:=Both A Index) (x,t) (Meter.readBack m b) (if t ≤ b then some t else none) x := by
  unfold Meter.readBack
  apply Sends.branch rfl
  change Sends h _ (if decide (t ≤ b) then _ else _) _ _
  by_cases ht : t ≤ b
  · rw [ite_eq_left (decide_eq_true ht),ite_eq_left ht]
    have hp := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (width m+1)
    have hu : t < 0+2^(depthBound (width m+1)) := by
      unfold depthBound
      omega
    exact (decode h x t _ 0 (Nat.zero_le _) hu).bind .first
  rw [ite_eq_right (by simpa using ht : ¬decide (t ≤ b) = true),ite_eq_right ht]
  exact .first

end Rank2.OnlineMeter

