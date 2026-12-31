import Rank2.OnlineInner.Branches

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineInner
open Online Internal Internal.Cut Internal.Sack Internal.Sack.Spin Rank2.OnlineInner.Packets
variable {m d k L c a b : ℕ} {A B : Wire}


namespace Rotation

def updateEC (d m : ℕ) (E : Wire) :
    EC (refresh (.seq .fst .fst) (.seq .snd .snd) :
      Code (Case E d m) (Docket d m)) permit 256 := by
  emit_ec [@refreshEC]

@[macro_inline] def localEC {E : Wire} {q : Inspect (Visit E d m) m}
    (e : EC q Packets.tariff a) (h : a+1024 ≤ Packets.tariff) :
    EC (localSolve q) Packets.tariff 0 := by
  have z : EC (refresh (.seq .fst .fst) (.seq .snd .snd) :
      Code (Case E d m) (Docket d m)) Packets.tariff 256 :=
    (updateEC d m E).mono (by decide) le_rfl
  emit_ec [e,z,@EC.totalOrd]

def partialEC (S : Cluster) (hd : 6 ≤ d) (o : Fin m) (e : Fin samples) (B : Bool) :
    EC (partialTest hd o (S.lib d m) e B) Packets.tariff 1024 := by
  emit_ec [@visitEC,@localEC,@auditEC]

def bothEC (S : Cluster) (hd : 6 ≤ d) (o : Fin m) (e : Fin samples) :
    EC (checkPair hd o (S.lib d m) e) Packets.tariff 2048 := by
  emit_ec [@partialEC]

def enlargedEC (S : Cluster) (d : ℕ) (o : Fin m) (e : Fin samples) :
    EC (enlarged o (S.lib d m) e) Packets.tariff 2048 := by
  emit_ec [@branchVisitEC,@localEC,wholeEC]

@[macro_inline] def allEC {F : Fin samples → Inspect A m}
    (e : ∀ i, EC (F i) Packets.tariff 2048) :
    EC (everySample F) Packets.tariff 4096 :=
  OnlineLocal.rangeLoop samples
    (P:=fun l => EC (sweep F l) Packets.tariff 4096)
    (fun _ => by rw [sweep];exact (emptyEC m).mono (by decide) (by decide))
    (fun i _ ih => by
      rw [sweep]
      exact ((e i).keep ((EC.snd.seq EC.fst).cond (fun _ => EC.snd)
        (fun _ => EC.fst.seq (ih ())) (by decide))).up (by decide))

end Rotation

end Rank2.OnlineInner
