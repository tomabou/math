import Rank2.OnlineInner.Map
import Rank2.OnlineInner.Eight

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineInner
open Online Internal Internal.Cut Internal.Sack Internal.Sack.Spin Internal.Frag
variable {m d k L c a b : ℕ} {A B : Wire}


namespace Rotation

def graphEC8 (d m : ℕ) : EC (graphAt d m) permit 8 := by emit_ec [graphEC]

def edgesEC (d : ℕ) (o : Fin m) : EC (Spin.edges d o) permit 512 := by
  emit_ec [graphEC8,@changeEC,@refreshEC]

def branchEC (d : ℕ) (o : Fin m) : EC (Spin.branch d o) Packets.tariff 2048 :=
  (((edgesEC d o).mono (show permit ≤ sweepCap by decide) le_rfl).seq
    (classifyEC o)).mono (by decide) (by decide)

def auditEC (S : Packets.Cluster) (hd : 6 ≤ d) (m : ℕ) :
    EC (Spin.audit hd (S.lib d m)) Packets.tariff 128 := by
  have t : EC (Spin.search hd m) Packets.tariff 32 :=
    (searchEC hd m).mono (by decide) le_rfl
  emit_ec [t,Packets.invokeEC]

def wholeEC (S : Packets.Cluster) (d m : ℕ) :
    EC (Spin.whole (S.lib d m)) Packets.tariff 1024 := by
  emit_ec [Packets.singleEC]

@[macro_inline] def packetEC {E : Wire} {U : Code A (Buffer d m)} {V : Code A E}
    (u : EC U permit a) (v : EC V permit b) (o : Fin m) (e : Fin samples)
    (z : Bool) (_h : 2*a+b+512 ≤ permit) :
    EC (Spin.packet U V o e z) permit (2*a+b+256) := by
  emit_ec [u,v,@changeEC]

def visitEC (d : ℕ) (o : Fin m) (e : Fin samples) (B : Bool) :
    EC (Spin.packet .arg (original d m) o e B) Packets.tariff 512 := by
  refine EC.mono (c:=permit) (a:=512) ?_ (by decide) le_rfl
  emit_ec [@packetEC]

def branchVisitEC (d : ℕ) (o : Fin m) (e : Fin samples) :
    EC (Spin.packet .fst .snd o e true : Code (Both (Buffer d m) (Branch m)) _)
      Packets.tariff 512 := by
  refine EC.mono (c:=permit) (a:=512) ?_ (by decide) le_rfl
  emit_ec [@packetEC]

end Rotation

end Rank2.OnlineInner
