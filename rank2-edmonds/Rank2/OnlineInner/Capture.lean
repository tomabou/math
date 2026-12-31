import Rank2.OnlineInner.Packet

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineInner
open Online Internal Internal.Cut Internal.Sack 
variable {m d k L c a b : ℕ} {A B : Wire}


namespace Packets

def entryEC (d m : ℕ) (i : Fin 6) :
    EC (Sack.entries d m i) permit 32 := by
  refine Fin.cases (by emit_ec) (fun x => ?_) i
  refine Fin.cases (by emit_ec) (fun y => ?_) x
  refine Fin.cases (by emit_ec) (fun z => ?_) y
  refine Fin.cases (by emit_ec) (fun u => ?_) z
  refine Fin.cases (by emit_ec) (fun t => ?_) u
  exact Fin.cases (by emit_ec) (fun a => Fin.elim0 a) t

def captureEC (d m : ℕ) : EC (capture d m) permit 32 := by
  emit_ec [entryEC]

def restrictUnit (hd : 6 ≤ d) (m : ℕ) : EC (restrictSix hd m) permit 0 := by
  emit_ec [@detectEC,@offerEC]

def recoverEC (hd : 6 ≤ d) (m : ℕ) : EC (recoverMinor hd m) tariff 64 :=
  ((captureEC d m).seq (restrictUnit hd m)).mono (by decide) (by decide)

def editsEC (d m : ℕ) : EC (edits d m) tariff 32 := by emit_ec

def takeEC (d m : ℕ) : EC (takeBoth d m) tariff 256 := by
  have e : EC (capture d m) tariff 32 := (captureEC d m).mono (show permit ≤ tariff by decide) le_rfl
  emit_ec [e,modesEC,editsEC]

end Packets

end Rank2.OnlineInner
