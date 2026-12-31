import Rank2.OnlineInner.Library

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineInner
open Online Internal Internal.Cut Internal.Sack 
variable {m d k L c a b : ℕ} {A B : Wire}


namespace Packets

abbrev tariff := 4194304

structure Cluster where
  vertex : Supply
  prime : OnlineWeight.Scheme
  radix : ℕ
  ok : 2 ≤ radix

noncomputable def Cluster.lib (S : Cluster) (d m : ℕ) :=
  pool (principal S.vertex S.prime) d m

def callEC (S : Cluster) (d : ℕ) (hk : k ≤ m) :
    EC (S.lib d m k hk) tariff 2048 :=
  (principalRun S.vertex S.prime d k).mono (by decide) (by decide)

def folderEC (d : ℕ) (hk : k ≤ m) : EC (Sack.packet d hk) permit 128 := by
  emit_ec [@dataEC]

def returnEC (d : ℕ) (hk : k ≤ m) :
    EC (Read.scatter (outputAddr d hk) (.seq .snd .snd)) permit 4 := by
  emit_ec [@scatterEC]

def solveEC (S : Cluster) (d : ℕ) (hk : k ≤ m) :
    EC (Sack.solve (S.lib d m k hk) hk) tariff 4096 :=
  ((((folderEC d hk).mono (by decide) le_rfl).seq (callEC S d hk)).keep
    ((EC.snd.seq EC.fst).pair ((returnEC d hk).mono (by decide) le_rfl))).up (by decide)

def invokeEC (S : Cluster) (d m : ℕ) : EC (invoke (S.lib d m)) tariff 8 := by
  refine EC.scan (a:=4) (b:=4096) ?_ ?_ (fun _ => (emptyEC m).mono (by decide) le_rfl)
  · intro i;emit_ec
  · intro i;exact solveEC S d (Nat.le_of_lt_succ i.isLt)

def modesEC (d m : ℕ) (u t : Bool) : EC (modes d m u t) tariff 128 := by emit_ec

def threeEC (S : Cluster) (d m : ℕ) : EC (three (S.lib d m)) tariff 256 := by
  emit_ec [invokeEC,modesEC]

end Packets

end Rank2.OnlineInner
