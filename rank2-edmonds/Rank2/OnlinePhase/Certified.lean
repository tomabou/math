import Rank2.OnlinePhase.Rate
import Rank2.OnlinePhase.Evaluate

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlinePhase
open Online Online.Ordinal
open Forest Forest.Epoch Forest.Epoch.Loop UniformForest OnlineAssets OnlineSchedule
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable {s p t v l u r : ℕ} {f : Rates} {j : Design m n p} {U : Assets f d m p}


theorem certified (h : Provided) : Certified :=
  ⟨implements h,rated,serve⟩

end Rank2.OnlinePhase

