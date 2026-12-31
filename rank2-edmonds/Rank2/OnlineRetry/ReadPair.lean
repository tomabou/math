import Rank2.OnlineRetry.Log

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineRetry
open Online Online.Ordinal
open Forest Forest.Circuit Forest.Secant Forest.Retry UniformForest
open OnlineAssets OnlinePack OnlineSecant UniformForest.Queue
open UniformDense (Post fill fill_ok)
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable {s u v t p r : ℕ} {E : Engine d m (Channel p)} {Z : Code A (Point d)}
    {Y : Memory m p} {D : Depot A m (Channel p) Unit}
    {W : Support m} {L : Layout Y} {o : Ref Y}

variable {q r : Circuit.Reader A (Key m J T)}

@[noinline,nospecialize] def readPairEval (q₀ : Guard (Circuit.Reader A (Key m J T)))
    (r₀ : Guard (Circuit.Reader A (Key m J T))) (Y₀ : Guard (Memory m p)) (W : Support m) (y : J)
    (l : UniformForest.Reader q₀.spec c t) (v : UniformForest.Reader r₀.spec c t) (ht : 8 ≤ t)
    (hc : 80 ≤ c) (u : Layout Y₀.spec)
    {L : Type} [Field L] [DecidableEq L] (hh : L → ℕ) (xx : Online.Storage A L) :=
  (report W y l v ht hc u).run hh xx

@[noinline,nospecialize] def readPair (q₀ : Guard (Circuit.Reader A (Key m J T)))
    (r₀ : Guard (Circuit.Reader A (Key m J T))) (Y₀ : Guard (Memory m p)) (W : Support m) (y : J)
    (l : UniformForest.Reader q₀.spec c t) (v : UniformForest.Reader r₀.spec c t) (ht : 8 ≤ t)
    (hc : 80 ≤ c) (u : Layout Y₀.spec) :
    FF' (Retry.scan Y₀.spec.forest W y q₀.spec r₀.spec) (record Y₀.spec) c (6100*(m+1)) where
  run hh xx := readPairEval q₀ r₀ Y₀ W y l v ht hc u hh xx
  ok := fun hh _ _ hrep => (report W y l v ht hc u).ok hh hrep
  same := fun hh ll xx => (report W y l v ht hc u).same hh ll xx

@[macro_inline] def readLog (W : Support m) (y : J) (l : UniformForest.Reader q c t)
    (v : UniformForest.Reader r c t) (ht : 8 ≤ t) (hc : 80 ≤ c) (u : Layout Y) :
    FF' (Retry.scan Y.forest W y q r) (record Y) c (6100*(m+1)) :=
  Guard.call (P:=fun q => (UniformForest.Reader q c t) → FF' (Retry.scan Y.forest W y q r) (record Y) c (6100*(m+1)))
    (fun q₀ l => Guard.call (P:=fun r => (UniformForest.Reader r c t) → FF' (Retry.scan Y.forest W y q₀.spec r) (record Y) c (6100*(m+1)))
    (fun r₀ v => Guard.call (P:=fun Y => (Layout Y) → FF' (Retry.scan Y.forest W y q₀.spec r₀.spec) (record Y) c (6100*(m+1)))
    (fun Y₀ u => readPair q₀ r₀ Y₀ W y l v ht hc u) Y u) r v) q l

end Rank2.OnlineRetry

