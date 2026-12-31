import Rank2.OnlinePack.Access
import Rank2.OnlineAssets.Program
import Rank2.UniformForest.Columns

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlinePack
open Online Online.Ordinal
open Forest Forest.Circuit Forest.Circuit.Palette Code OnlineAssets
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable {s u v t p r : ℕ} {q : Desk A m (Channel p) T s} {f : Code A (Point s)}
     {E : Engine d m (Channel p)} {Y : Tool m s (Channel p)} {Z : Code A (Point d)}
structure Station (q : Desk A m (Channel p) T s) (c t : ℕ) where
  center : EC q.center c t
  base : ∀ i, EC (q.base i) c t
  west : ∀ i j, EC (q.west i j) c t
  east : ∀ i j, EC (q.east i j) c t

namespace Station

@[macro_inline] def mono (e : Station q c t) (hc : c ≤ n) (ht : t ≤ v) : Station q n v :=
  ⟨e.center.mono hc ht,fun i => (e.base i).mono hc ht,
    fun i j => (e.west i j).mono hc ht,fun i j => (e.east i j).mono hc ht⟩

@[macro_inline] def pull (e : Station q c t) {y : Code B A} (ey : EC y c b) :
    Station (q.pull y) c (t+b+1) :=
  ⟨(ey.seq e.center).up (by omega),fun i => (ey.seq (e.base i)).up (by omega),
    fun i j => (ey.seq (e.west i j)).up (by omega),fun i j => (ey.seq (e.east i j)).up (by omega)⟩

@[macro_inline] def before (e : Station q c t) (B : Wire) :
    Station (q.pull (Code.fst (B:=B))) c (t+2) := e.pull .fst

@[macro_inline] def restrict (e : Station q c t) (τ : Fin r → Fin s) :
    Station (q.restrict τ) c t :=
  ⟨e.center,e.base,fun i j => e.west i (τ j.1,j.2),
    fun i => e.east (τ i.1,i.2)⟩

@[macro_inline] def core (e : Station q c t) (σ : Fin s → Fin m) (i j : Line s) :
    EC (q.core σ i j) c t := e.west (Internal.Bundle.atLine σ i) j

@[macro_inline] def access (e : Station q c t) (σ : Fin s → Fin m) (hc : t+2 ≤ c) :
    Reads (q.access σ) c t := by
  refine ⟨fun i => (e.center.atIdx (σ i) (by omega)).up (by omega),e.core σ,e.base,?_,?_⟩
  · rintro (⟨i,j⟩|⟨i,j⟩|a) x
    · exact e.west i x
    · exact e.west i x
    · exact (EC.lit _ (by omega)).up (by omega)
  rintro i (⟨j,k⟩|⟨j,k⟩|a)
  · exact e.east i (.inl k)
  · exact e.east i (.inr k)
  · exact (EC.lit _ (by omega)).up (by omega)

@[macro_inline] def masked (e : Station q c t) (σ : Fin s ↪ Fin m)
    (y : EC f c b) (hc : 2*t+b+8 ≤ c) : EC (q.masked σ f) c t :=
  UniformForest.Activation.replace σ e.center
    (fun i => (y.atIdx i (by omega)).up (by omega)) (by omega)

end Station

end Rank2.OnlinePack

