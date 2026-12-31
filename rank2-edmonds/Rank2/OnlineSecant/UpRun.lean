import Rank2.OnlineSecant.Hidden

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

@[noinline,nospecialize] def upRun (hd : 15 ≤ d) (g : Guard (Engine d m (Channel p))) (f : Runner g.spec c)
    (y : Channel p) (s : ℕ) (A : Wire) (I : Type)
    (F : Guard (Fintype I)) (L : Guard (Address I))
    (G : Guard (Node m I)) (σ : Guard (I ↪ Fin m)) (x : Frame m)
    (h : @Valid m I L.spec F.spec x σ.spec G.spec)
    (Z : Guard (Code A (Point d)))
    (Q R : Guard (Desk A m (Channel p) Unit (count (@Node.area m I F.spec G.spec))))
    (t : ℕ) (z : EC Z.spec c t) (a : Station Q.spec c t) (b : Station R.spec c t)
    (D : Halves m) (hd₀ : Sections D G.spec) (hb : Budget c t s (n+1) N)
    (ih : Hidden hd g.spec y s n c N) (e : Support m)
    {K : Type} [Field K] [DecidableEq K] (w : K → ℕ)
    (v : Online.Storage (@Down m I F.spec A G.spec (Channel p)) K) :=
  letI := F.spec
  letI := L.spec
  (children f (reveal ih) z a b h hd₀ hb e).run w v

end Rank2.OnlineSecant

