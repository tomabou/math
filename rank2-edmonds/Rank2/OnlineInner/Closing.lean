import Rank2.OnlineInner.Portrait

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineInner
open Online Internal Internal.Bridge Internal.Bridge.Scene
variable {m d k L c a b : ℕ} {A B : Wire}


def seekStepEC (hd : trials m ≤ d) : EC (seekStep hd) permit 8 := by
  emit_ec [portraitEC,verifyEC,@EC.scan]

def finishEC (hd : trials m ≤ d) : ∀ n, EC (finish hd n) permit 8 :=
  descend (P:=fun n => EC (finish hd n) permit 8)
    (fun _ => by rw [finish];emit_ec)
    (fun n ih => by
      rw [finish]
      emit_ec [ih (),sweepEC,@sitesEC,@seekStepEC,portraitEC,passesEC])

def closingEC (hd : trials m ≤ d) : EC (closing hd) permit 512 := by
  emit_ec [@launchEC,@finishEC]

end Rank2.OnlineInner
