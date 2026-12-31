import Rank2.OnlineMeter.Read
import Rank2.OnlineMeter.Freeze
import Rank2.OnlineMeter.Potential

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

theorem budgetTrace (h : K → ℕ) (x : A K) (D : Swing e) (hb : b ≤ width m) :
    Sends h x (Meter.budget D b) (if D.spent ≤ b then some D.spent else none) x := by
  have hl : Sends h x (frozenFlags e.flight.ledger) D.Z.frozen x :=
    lockTrace h x e.flight.ledger
  refine hl.bind ?_
  change Sends h x (Flow.keep (Meter.account D) (Meter.readBack m b)) _ _
  have hr : (Code.run h (Meter.account D) x).peak = 0 := Quiet.charge D
  have hv : (Code.run h (Meter.account D) x).val = D.spent :=
    (Code.run_same _ _ (height none) x).1.trans (Meter.account_ok none x D).1
  unfold Flow.keep
  apply Sends.after
  · simp only [Code.run,Run.bind_peak,Run.pure,hr,Nat.max_zero]
  simp only [Code.run,Run.bind_val,Run.pure,hv]
  exact readTrace h x D.spent hb

@[macro_inline] def budget (D : Swing e) (v : Layout S.Y) (u : Layout D.Z)
    (g : Flags S.Y e.flight.changes) (spent size b : ℕ)
    (hs : spent = S.spent) (he : size = e.size) (hb : b ≤ width m) :
    UniformForest.Marks (A:=A) (Meter.budget D b) id c (allowance m) where
  run _ _ := estimate v u g spent size b
  ok := by
    intro K _ _ N h x y hx
    have hi := estimate_ok v u g spent size b hs he
    obtain ⟨w,ht⟩ := budgetTrace h x D hb
    rw [hi.val]
    refine ⟨w,ht,hi.work.trans ?_⟩
    refine (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_right _ ?_)
    have := rate_large (N+w);omega
  same _ _ _ := ⟨rfl,rfl⟩

end Rank2.OnlineMeter

