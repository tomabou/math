import Rank2.OnlinePrime.Walk
import Rank2.OnlinePrime.GuardScan
import Rank2.Prime.TreeOrder

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlinePrime
open Online Internal _root_.Rank2.Prime
open _root_.Rank2.Prime.Scan
open Internal.Cut.Queue
variable {d m : ℕ} {A B : Wire}

variable (o : Fin m)

def changeEC (i : Fin m) :
    EC (Code.keep (take o) (change i)) 8192 128 := by
  emit_ec [@EC.scanGuarded]

theorem changed (i : Fin m) : AtLeast (Code.keep (take o) (change i)) 1 := by
  intro K _ _ h x
  rw [Code.run,Run.bind_work]
  unfold change
  simp only [Code.run,Run.bind_work,Run.step,Run.pure]
  omega

def advanced : EC (advance o m le_rfl) budget 48 :=
  descend (P:=fun k => ∀ hk : k ≤ m, EC (advance o k hk) budget 48)
    (fun _ _ => by rw [advance]; emit_ec)
    (fun k ih hk => by
      rw [advance]
      exact (ih () (Nat.le_of_succ_le hk)).keepWork (changeEC o ⟨k,hk⟩)
        (changed o _) (by decide) (by decide)) m le_rfl

def orderedEC (d : ℕ) : EC (Scan.order d o) budget 80 := by
  emit_ec [@advanced]

end Rank2.OnlinePrime

