import Rank2.OnlineInner.Observed
import Rank2.OnlineInner.Eight

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineInner
open Online Internal Internal.Cut Internal.Sack Internal.Sack.Spin Internal.Frag
variable {m d k L c a b : ℕ} {A B : Wire}


namespace Rotation

def candidateEC (e : Trial) : EC (candidate e) permit 16 := by
  rcases e with ⟨x,y⟩
  cases y <;> emit_ec

def validEC : EC Spin.valid permit 0 := by
  have e : EC (unitValue Spin.first.base) permit 64 :=
    Frame.first.base.point.mono (by decide) le_rfl
  have f : EC (unitValue Spin.second.base) permit 64 :=
    Frame.second.base.point.mono (by decide) le_rfl
  have g : EC (unitValue Spin.second.cross) permit 64 :=
    Frame.stop.point.mono (by decide) le_rfl
  emit_ec [e,f,g]

def chooseEC : EC probeSelect permit 16 := by
  rw [probeSelect_eq]
  emit_ec [@EC.scan,candidateEC,validEC]

def aimEC (hd : 23 ≤ d) (o : Fin m) : EC (aim hd o) permit 256 := by
  emit_ec [chooseEC,@chartEC]

def coefficientEC (e : Goal) : EC (Spin.coeff e) permit 8 :=
  ((Frame.goal e).coeff.vector 49 (by decide)).adjust (coeff_eq e).symm

def excludeEC : EC exclude permit 8 := by
  have e : EP rule := by emit_ep
  exact e.vector 49 (by decide)

def writeEC (d m : ℕ) (t : Task m) : EC (Spin.write d m t) permit 256 := by
  rcases t with ⟨i,j,e⟩|r
  · rw [Spin.write]; emit_ec [coefficientEC,@chartBase]
  · rw [Spin.write]; emit_ec [excludeEC]

noncomputable def batch (S : Packets.Cluster) (d m : ℕ) : Avoid d m :=
  OnlineFast.avoidRows S.radix d (amount m) 48

def batchEC (S : Packets.Cluster) (d m : ℕ) : EC (batch S d m) permit 512 :=
  OnlineFast.avoidRun S.ok d (amount m) 48 (by decide)

def drawEC (S : Packets.Cluster) (d m : ℕ) :
    EC (draw (batch S d m)) permit 1024 := by
  emit_ec [batchEC,writeEC]

def insertEC (d m : ℕ) (e : Fin samples) : EC (Spin.insert d m e) permit 8 := by emit_ec

def sampleEC (S : Packets.Cluster) (d m : ℕ) : EC (Spin.sample (batch S d m)) sweepCap 32 :=
  OnlineLocal.rangeLoop samples
    (P:=fun l => EC (fill (batch S d m) l) sweepCap 32)
    (fun _ => by rw [fill];emit_ec)
    (fun i _ ih => by
      rw [fill]
      refine keepStep (ih ()) ((drawEC S d m).keep (insertEC d m i)) ?_
      refine AtLeast.weaken (AtLeast.keep (AtLeast.none _) (AtLeast.tab _)) ?_
      simp only [samples];decide)

end Rotation

end Rank2.OnlineInner
