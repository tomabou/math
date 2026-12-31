import Rank2.OnlineSecant.Scene
import Rank2.UniformForest.Exterior
import Rank2.UniformForest.Series

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineSecant
open Online Online.Ordinal
open Forest Forest.Circuit Forest.Secant OnlineAssets OnlinePack
open UniformDense (fill Post fill_ok)
open UniformForest
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable {s u v t p r : ℕ} {E : Engine d m (Channel p)} {Z : Code A (Point d)}
   {G : Node m I} {σ : I ↪ Fin m}

variable {U : Type} {q : Circuit.Reader A (Key m J T)} {q' : Circuit.Reader A (Key m J U)}

@[macro_inline] def seekFirst {f : I → Code A Flag} (l : List I)
    (e : ∀ i, EC (f i) c b) (hc : b+16 ≤ c) :
    UniformForest.Marks (Flow.first f l) id c 1 := by
  refine Search.first (descendList (P:=fun k => EF (Large.Flow.seek f k) c 1)
    (fun _ => EF.ret none) (fun i k ih => ?_) l)
  exact (EF'.test (view:=id) (e i) (fun _ => EF.ret (some i)) (fun _ => ih ())
    (by omega)).pad

@[macro_inline] def frozen (y : J)
    (l : UniformForest.Reader q c t) (r : UniformForest.Reader q' c t)
    (ht : 8 ≤ t) : UniformForest.Reader (paired y q q') c t := by
  refine ⟨?_,l.room⟩
  rintro (⟨i,j⟩|⟨i,j⟩|(p|⟨i,j⟩))
  · exact r.slot _
  · exact r.slot _
  · exact l.slot _
  · exact (UniformForest.charge (l.sum (Circuit.edge y i j)) 8).up ht

@[macro_inline] def test (y : J)
    (l : UniformForest.Reader q c t) (r : UniformForest.Reader q' c t)
    (ht : 8 ≤ t) (a : Secant.Choice m) :
    EC (Secant.check y q q' a) c 64 :=
  UniformForest.charge (UniformForest.Reader.nonzero ((frozen y l r ht).sum
    (Secant.compare y a.1 a.2)) (by have := l.room;omega)) 64

@[macro_inline] def inspect (y : J)
    (l : UniformForest.Reader q c t) (r : UniformForest.Reader q' c t)
    (ht : 8 ≤ t) (hc : 80 ≤ c) (es : List (Link m)) :
    UniformForest.Marks (Secant.detect y q q' es) id c 1 :=
  seekFirst (Secant.choices es) (test y l r ht) hc

end Rank2.OnlineSecant

