import Rank2.OnlineInner.Orders
import Rank2.OnlineInner.Boxes
import Rank2.OnlineInner.Short

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineInner
open Online Internal Internal.Star Internal.Star.Board
variable {m d k L c a b : ℕ} {A B : Wire}


namespace Route

def stepEC (i : Fin m) : EC (Ride.change i) basic 16 := by emit_ec

theorem step_floor (i : Fin m) : AtLeast (Ride.change i) 1 := by
  unfold Ride.change
  refine AtLeast.pair (m:=1) (n:=0) ?_ (AtLeast.none _)
  intro K _ _ h x
  rw [Code.run]
  simp only [Run.bind_work,Run.step]
  omega

def chooseEC (m : ℕ) : EC (Ride.choose m) basic 8 := by emit_ec [@EC.scan]
def parentEC (m : ℕ) : EC (Ride.parent m) basic 8 := by emit_ec [@EC.scan]
def advanceEC (m : ℕ) : ∀ n (h : n ≤ m), EC (Ride.advance m n h) permit 16 :=
  descend (P:=fun n => ∀ h : n ≤ m, EC (Ride.advance m n h) permit 16)
    (fun _ _ => by rw [Ride.advance];emit_ec)
    (fun n ih h => by
      rw [Ride.advance]
      exact keepStep (ih () (by omega))
        ((chooseEC m).keep ((parentEC m).keep (stepEC ⟨n,h⟩)))
        (suffix_floor (suffix_floor (step_floor _))))

def buildEC (m : ℕ) : EC (Ride.build m) permit 32 := by emit_ec [advanceEC]
def beginEC (d m L : ℕ) : EC (Board.begin d m L) permit 128 := by
  emit_ec [@layoutEC,@Rebase.screenEC,BoxRuns.inspectEC,buildEC]

end Route

end Rank2.OnlineInner
