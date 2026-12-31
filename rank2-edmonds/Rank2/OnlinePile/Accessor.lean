import Rank2.OnlinePile.Scan
import Rank2.UniformForest.Display

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlinePile
open Online Online.Ordinal
open Forest Forest.Circuit OnlineAssets OnlinePack UniformForest.Travel
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable {s u v t p r : ℕ} {E : Engine d m (Channel p)} {Z : Code A (Point d)}
variable {D : Depot A m (Channel p) Unit} {x : UniformForest.Road m} {V : Support m}

structure Accessor (D : Depot A m (Channel p) Unit) (c t : ℕ) where
  center : EC D.center c t
  base : UniformForest.Reader D.base c t
  showAt : UniformForest.Display D c t

@[macro_inline] def Accessor.pull (e : Accessor D c t) {f : Code B A} (y : EC f c b)
    (hc : b+t+2 ≤ c) : Accessor (D.pull f) c (b+t+1) :=
  ⟨y.seq e.center,⟨fun k => y.seq (e.base.slot k),hc⟩,e.showAt.pull y⟩

@[macro_inline] def Accessor.mono (e : Accessor D c t) (hc : c ≤ N) (ht : t ≤ u)
    (hu : u+1 ≤ N) : Accessor D N u :=
  ⟨e.center.mono hc ht,⟨fun k => (e.base.slot k).mono hc ht, hu⟩,
    ⟨fun x g h => (e.showAt.atMask x g h).mono hc ht⟩⟩

@[macro_inline] def Accessor.before (e : Accessor D c t) (B : Wire)
    (hc : t+4 ≤ c) : Accessor (D.pull (Code.fst (B:=B))) c (t+2) :=
  (e.pull EC.fst (by omega)).mono le_rfl (by omega) (by omega)

@[macro_inline] def Accessor.openAt (e : Accessor D c t) (V : Support m) (hc : 32 ≤ c) :
    Station (D.openAt V) c (t+2) := by
  refine ⟨(EC.fst.seq e.center).up (by omega),fun k => (EC.fst.seq (e.base.slot k)).up (by omega),?_,?_⟩
  · intro i j;emit_ec
  · intro i j;emit_ec

end Rank2.OnlinePile

