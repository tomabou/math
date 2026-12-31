import Rank2.OnlineInner.Components
import Rank2.OnlineInner.Column
import Rank2.Internal.BagMachine

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineInner
open Online Internal Internal.Cut
variable {m d k L c a b : ℕ} {A B : Wire}


namespace Bags
def test (i : Fin m) : EC (columnTest (Bag.probe m) i) permit 0 := by
  emit_ec [@serialEC]

def survey (o : Fin m) : EC (examine (Bag.probe m) o) sweepCap 128 := by
  refine EC.mono (c:=permit) ?_ (by decide) le_rfl
  emit_ec [@test,@searchEC,packEC]

def tint (i : Fin m) : EC (color (Bag.probe m) i) permit 0 := by emit_ec

theorem tinted (i : Fin m) : AtLeast (color (Bag.probe m) i) 1 := by
  intro K _ _ h x
  unfold color
  dsimp only
  rw [Code.run]
  simp only [Run.bind_work,Run.step]
  omega

def painted (m : ℕ) : ∀ k (h : k ≤ m), EC (shade (Bag.probe m) k h) sweepCap 8 :=
  descend (P:=fun n => ∀ h : n ≤ m, EC (shade (Bag.probe m) n h) sweepCap 8)
    (fun _ _ => by rw [shade];emit_ec)
    (fun n ih h => by
      rw [shade]
      exact keepStep (ih () (by omega)) (tint ⟨n,h⟩) (tinted _))

def cross (o : Fin m) : ∀ n, EC (execute (Bag.probe m) o n) sweepCap 8 :=
  descend (P:=fun n => EC (execute (Bag.probe m) o n) sweepCap 8)
    (fun _ => by rw [execute];emit_ec)
    (fun n ih => by rw [execute];emit_ec [@EC.allTests,painted,@survey,ih ()])

def initial (x y : Fin m) : EC (Bag.initial x y) sweepCap 16 := by
  have l : EC (Cut.emit (World (Edges m) m) ({x,y}ᶜ)) sweepCap 2 :=
    masksEC (fun i => decide (¬ (i=x ∨ i=y))) (by simp)
  have r : EC (Cut.emit (World (Edges m) m) {x,y}) sweepCap 2 :=
    masksEC (fun i => decide (i=x ∨ i=y)) (by simp)
  exact (EC.arg.pair ((EC.addr x).pair (l.pair r))).up (by decide)

end Bags

end Rank2.OnlineInner
