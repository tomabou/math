import Rank2.OnlineInner.Column
import Rank2.OnlineInner.Components

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineInner
open Online Internal Internal.Cut
variable {m d k L c a b : ℕ} {A B : Wire}


def shadeEC (d m : ℕ) : ∀ k (h : k ≤ m), EC (shade (Gate.cross d m) k h) sweepCap 8 :=
  descend (P:=fun n => ∀ h : n ≤ m, EC (shade (Gate.cross d m) n h) sweepCap 8)
    (fun _ _ => by rw [shade];emit_ec)
    (fun n ih h => by
      rw [shade]
      exact keepStep (ih () (by omega)) (colorEC d ⟨n,h⟩) (color_floor d _))

def examineRun (d : ℕ) (o : Fin m) :
    EC (examine (Gate.cross d m) o) sweepCap 128 :=
  (examineEC d o).mono (by decide) le_rfl

def divideRun (d : ℕ) (o : Fin m) : ∀ n, EC (execute (Gate.cross d m) o n) sweepCap 8 :=
  descend (P:=fun n => EC (execute (Gate.cross d m) o n) sweepCap 8)
    (fun _ => by rw [execute];emit_ec)
    (fun n ih => by rw [execute];emit_ec [@EC.allTests,shadeEC,@examineRun,ih ()])

def queueRun (o : Fin m) : EC (Queue.order o) sweepCap 48 :=
  (Breadth.orderEC o).mono (by decide) le_rfl

def splitRun (d : ℕ) (o : Fin m) :
    EC (decompose (Gate.cross d m) o) sweepCap 128 := by
  emit_ec [@queueRun,@startEC,@divideRun]

def probeRun (d m : ℕ) : EC (Gate.cross d m) sweepCap 64 :=
  (accessTest d m).mono (by decide) le_rfl

def matrixRun (d m : ℕ) : EC (Gate.matrix d m) sweepCap 8 :=
  (edgesEC d m).mono (by decide) le_rfl

def partitionRun (d : ℕ) (o : Fin m) : EC (partition d o) sweepCap 256 := by
  emit_ec [matrixRun,probeRun,@splitRun,@DFS.labelEC]

def indexRun (d : ℕ) (x : Fin m) : EC (Cut.index d x) permit 64 := by
  emit_ec [packEC]

def selectRun (d : ℕ) (o x : Fin m) : EC (Cut.select d o x) permit 8 := by
  emit_ec

end Rank2.OnlineInner
