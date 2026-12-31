import Rank2.OnlineStart.Attach
import Rank2.OnlineCache.Empty
import Rank2.UniformForest.Connect
import Rank2.UniformForest.GainFast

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

open Meso Epoch.Start

@[macro_inline] def readBase (d m n p : ℕ) (hc : 512 ≤ c) :
    UniformForest.Reader (Start.reader d m n p) c 64 := by
  unfold Start.reader Start.columns Start.tables
  apply UniformForest.Reader.rebuilt
  · intro i j;emit_ec
  · intro i j;emit_ec
  · intro i;emit_ec
  · intro i;emit_ec
  · omega

@[macro_inline] def leftBase (d m n p : ℕ) (hc : 512 ≤ c) (i : Fin n) (j : Line m) :
    EC (Start.left d m n p i j) c 64 := by
  unfold Start.left Start.tables
  emit_ec

@[macro_inline] def initBase (m n p : ℕ) (hc : 512 ≤ c) :
    EC (Delay.init m n p) c 100 := by
  unfold Delay.init
  emit_ec

variable {G : Berth m p}

@[macro_inline] def build (d : ℕ) (r : EntranceLog n G) (hc : 512 ≤ c) :
    EC (Start.build d r) c 1024 := by
  let hv := OnlineCache.emptyEC (Start.Seed d m n p) r (show 128 ≤ c by omega)
  let t := initBase m n p hc
  let z : EC (Code.seq (.fst (B:=Mat (Line m) (Line m))) (tables d m n p)) c 32 := by
    unfold Start.tables
    emit_ec
  let s : EC (Start.form d r).store c 512 := by
    unfold Start.form Registers.store Start.tables Start.columns
    emit_ec
  exact (((z.seq t).pair hv).keep s).mono le_rfl (by decide)

end Rank2.OnlineStart

