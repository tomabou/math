import Rank2.OnlineInner.Checks

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineInner
open Online Internal Internal.Cut Internal.Sack Internal.Sack.Spin Rank2.OnlineInner.Packets
variable {m d k L c a b : ℕ} {A B : Wire}


namespace Rotation

@[macro_inline] def checkAllRaw (S : Cluster) (hd : 6 ≤ d) (o : Fin m) :
    EC (everySample (checkPair hd o (S.lib d m))) Packets.tariff 4096 := by
  exact allEC (bothEC S hd o)

@[noinline,nospecialize] def checkAllEval (S : Cluster) (hd : 6 ≤ d) (o : Fin m)
    {K : Type} [Field K] [DecidableEq K] (h : K → ℕ) (x : Online.Storage (Buffer d m) K) :=
  (checkAllRaw S hd o).run h x

@[noinline,nospecialize] def checkAll (S : Cluster) (hd : 6 ≤ d) (o : Fin m) :
    EC (everySample (checkPair hd o (S.lib d m))) Packets.tariff 4096 where
  run h x := checkAllEval S hd o h x
  ok := fun h _ _ hx => (checkAllRaw S hd o).ok h hx
  same := fun h z x => (checkAllRaw S hd o).same h z x

@[macro_inline] def extraAllRaw (S : Cluster) (d : ℕ) (o : Fin m) :
    EC (everySample (enlarged o (S.lib d m))) Packets.tariff 4096 := by
  exact allEC (enlargedEC S d o)

@[noinline,nospecialize] def extraAllEval (S : Cluster) (d : ℕ) (o : Fin m)
    {K : Type} [Field K] [DecidableEq K] (h : K → ℕ) (x : Online.Storage (Both (Buffer d m) (Branch m)) K) :=
  (extraAllRaw S d o).run h x

@[noinline,nospecialize] def extraAll (S : Cluster) (d : ℕ) (o : Fin m) :
    EC (everySample (enlarged o (S.lib d m))) Packets.tariff 4096 where
  run h x := extraAllEval S d o h x
  ok := fun h _ _ hx => (extraAllRaw S d o).ok h hx
  same := fun h z x => (extraAllRaw S d o).same h z x

def stageEC (S : Cluster) (hd : 6 ≤ d) (o : Fin m) :
    EC (principalStage hd o (S.lib d m)) Packets.tariff 8192 := by
  emit_ec [@checkAll,@extraAll,@branchEC]

end Rotation

end Rank2.OnlineInner
