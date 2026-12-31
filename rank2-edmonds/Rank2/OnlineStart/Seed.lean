import Rank2.Forest.Admitted
import Rank2.UniformForest.BerthData
import Rank2.UniformForest.GuardLane

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineStart
open Online Online.Ordinal
open Forest Forest.Epoch Forest.Circuit UniformForest UniformForest.Queue
open UniformDense (Post)
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable {p t v u : ℕ} {Y : Memory m p} {D : Support m}
    {r : Road m} {l : Layout Y} {o : Queue.Ref Y}
    {q : Circuit.Reader A (Key m (Channel p) Unit)}
    {L : Bank A (Fin n) (Line m)} {Z : Bank A (Line m) (Fin p)}
    {x : Activation.Spots m p} {X : Pointers Y.forest.active p}

structure Seed (n : ℕ) (B : Berth m p) where
  log : Guard (EntranceLog n B)
  files : Interior.Protect.Files (Start.lane log.spec)

noncomputable def Seed.view {B : Berth m p} (u : Seed n B) : Lane m p :=
  Start.lane u.log.spec

def budget (m : ℕ) := 100000000 * (m+1) * Online.limit (m+1)^3

abbrev Enter := ∀ (d m n p : ℕ) (hd : 15 ≤ d) (B : Exterior.BerthData m p),
  FF' (Start.enter hd n B.view) (Option.map (Seed.view (n:=n) (B:=B.view)))
    100000000 (budget m)

end Rank2.OnlineStart

