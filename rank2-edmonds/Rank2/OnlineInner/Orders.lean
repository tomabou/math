import Rank2.OnlineInner.Charge
import Rank2.OnlineInner.Dense
import Rank2.Internal.Dispatch
import Rank2.Internal.Kosaraju

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineInner
open Online Internal Internal.Cut
variable {m d k L c a b : ℕ} {A B : Wire}


abbrev basic := 65536

def packingStep (i : Fin m) : EC (Packing.step i) basic 0 := by emit_ec

def packEC (m : ℕ) : ∀ n (h : n ≤ m), EC (Packing.pack m n h) permit 16 :=
  descend (P:=fun n => ∀ h : n ≤ m, EC (Packing.pack m n h) permit 16)
    (fun _ _ => by rw [Packing.pack];emit_ec)
    (fun n ih h => by
      rw [Packing.pack]
      exact keepStep (ih () (by omega)) (packingStep ⟨n,h⟩) test_floor)

namespace Breadth
open Internal.Cut.Queue

def changeEC (i : Fin m) : EC (Queue.change i) basic 32 := by emit_ec
def takeEC (o : Fin m) : EC (Queue.take o) basic 0 := by emit_ec [@EC.scan]

theorem changes (i : Fin m) : AtLeast (Queue.change i) 1 := by
  unfold Queue.change
  refine AtLeast.pair (m:=1) (n:=0) ?_ (AtLeast.none _)
  intro K _ _ h x
  rw [Code.run]
  simp only [Run.bind_work,Run.step]
  omega

def queueEC (o : Fin m) : ∀ n (h : n ≤ m), EC (Queue.advance o n h) permit 32 :=
  descend (P:=fun n => ∀ h : n ≤ m, EC (Queue.advance o n h) permit 32)
    (fun _ _ => by rw [Queue.advance];emit_ec)
    (fun n ih h => by
      rw [Queue.advance]
      exact keepStep (ih () (by omega)) ((takeEC o).keep (changeEC ⟨n,h⟩))
        (suffix_floor (changes _)))

def orderEC (o : Fin m) : EC (Queue.order o) permit 48 := by
  emit_ec [@queueEC]

end Breadth

namespace DFS
open Internal.Cut.Scc
def betterEC (i : Fin m) : EC (better i) basic 0 := by emit_ec

def bestEC (o : Fin m) : ∀ n (h : n ≤ m), EC (best o n h) permit 8 :=
  descend (P:=fun n => ∀ h : n ≤ m, EC (best o n h) permit 8)
    (fun _ _ => by rw [best];emit_ec)
    (fun n ih h => by
      rw [best]
      exact keepStep (ih () (by omega)) (betterEC ⟨n,h⟩) test_floor)

def beforeEC (o : Fin m) : EC (top o) permit 32 := by emit_ec [@bestEC]
def nextEC (o : Fin m) : EC (pick o) permit 32 := by emit_ec [@bestEC]
def stepEC (m k : ℕ) : EC (Scc.tick m k) permit 0 := by emit_ec

def favEC (o : Fin m) : EC (options o) permit 64 := by emit_ec [@bestEC]
def extendEC (m : ℕ) : EC (Scc.extend m) permit 0 := by emit_ec

end DFS

end Rank2.OnlineInner
