import Rank2.OnlineBool.Library
import Rank2.OnlinePrime.Service
import Rank2.Prime.WeightGate

set_option autoImplicit false
namespace Rank2.OnlineWeight
open Online Internal _root_.Rank2.Prime
open _root_.Rank2.Prime.Weight BoolMM OnlinePrime
variable {d m : ℕ} {A B : Wire}


instance : Listing Gate where
  fee := 1
  empty := false
  make _ := .step [.twins,.near,.far,.side,.shift] 40
  test := by simp [Run.step]
  sorted := by
    change Sorted ([.twins,.near,.far,.side,.shift] : List Gate)
    unfold Sorted
    decide
  all := by intro i;cases i <;> simp [Run.step]
  work := (show 40 ≤ 16*5+8 by decide).trans (Listing.base_fee 5)
  peak := rfl

def libraryEC (b : UniformMM.Config) {k : ℕ} (hk : 2 ≤ k) (d : ℕ) (o : Fin m) :
    EC ((OnlineBool.library b k d m).probe o) 65536 4096 :=
  OnlineBool.probeEC b hk d o (by decide)

end Rank2.OnlineWeight

