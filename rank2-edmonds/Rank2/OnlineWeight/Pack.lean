import Rank2.OnlineWeight.Triple
import Rank2.Prime.WeightSparse
import Rank2.Auto.Continuation
import Rank2.Online.Descend

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineWeight
open Online Internal _root_.Rank2.Prime
open _root_.Rank2.Prime.Weight BoolMM OnlinePrime
variable {d m : ℕ} {A B : Wire}


open Internal.Cut

def insertEC (i : Fin m) : EC (Packing.step i) 8192 128 := by emit_ec

theorem stepWork (i : Fin m) : AtLeast (Packing.step i) 1 :=
  AtLeast.cond (AtLeast.none _) (AtLeast.none _) (AtLeast.none _)

def packedEC (m : ℕ) : EC (Packing.pack m m le_rfl) factor 64 :=
  descend (P:=fun j => ∀ hj : j ≤ m, EC (Packing.pack m j hj) factor 64)
    (fun _ _ => by rw [Packing.pack]; emit_ec)
    (fun i ih hi => by
      rw [Packing.pack]
      exact (ih () (Nat.le_of_succ_le hi)).keepWork (insertEC ⟨i,hi⟩)
        (stepWork _) (by decide) (by decide)) m le_rfl

def prepEC (d m : ℕ) : EC (Weight.prepare d m) factor 32 := by emit_ec [packedEC]

def sparseEC (d n : ℕ) (o : Fin m) (r : Rule) : EC (sparse d n o r) factor 64 :=
  sweepEC r (by emit_ec) (fun _ => by emit_ec) (fun _ => by emit_ec)
    (fun _ => by emit_ec) (fun _ => by emit_ec) (by decide)

end Rank2.OnlineWeight

