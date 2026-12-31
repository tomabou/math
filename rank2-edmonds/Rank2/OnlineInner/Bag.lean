import Rank2.OnlineInner.Owners
import Rank2.OnlineInner.Partition

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineInner
open Online Internal Internal.Cut
variable {m d k L c a b : ℕ} {A B : Wire}


namespace Bags

def climbEC (o : Fin m) : ∀ n, EC (Bag.runClimb o n) sweepCap 8 :=
  descend (P:=fun n => EC (Bag.runClimb o n) sweepCap 8)
    (fun _ => by rw [Bag.runClimb];emit_ec)
    (fun n ih => by
      rw [Bag.runClimb]
      refine keepStep (ih ()) (C:=permit) (b:=2) ?_ ?_
      · emit_ec
      · refine AtLeast.weaken (AtLeast.tab _) ?_
        rw [Fintype.card_fin]
        exact o.pos)

def topEC (x y : Fin m) : EC (Bag.runTop {x,y}ᶜ x) sweepCap 16 := by
  let q : Code (Track m) (Track m) := .tab (fun i => if ¬ (i=x ∨ i=y) then
    .atIdx .arg i else .addr i)
  have h : Bag.runTop {x,y}ᶜ x = .seq (Bag.runClimb x m) q := by
    unfold Bag.runTop q
    congr 2
    funext i
    by_cases hi : i = x ∨ i = y <;> simp [hi]
  rw [h]
  unfold q
  emit_ec [@climbEC]

def solveEC (o x y : Fin m) : EC (Bag.solve o x y) sweepCap 128 := by
  emit_ec [@initial,@cross,@queueRun,@topEC]

def isPrime (hm : 5 ≤ m) : EC (Bag.primality hm) sweepCap 0 := by
  emit_ec [@solveEC,@EC.allTests]

def packEC (o x y r : Fin m) : EC (Bag.pack o x y r) sweepCap 512 := by
  emit_ec [@solveEC]

end Bags

end Rank2.OnlineInner
