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

@[noinline,nospecialize] def runLeaf (hd : 15 ≤ d) (g : Guard (Engine d m (Channel p))) (f : Runner g.spec c)
    (y : Channel p) (s : ℕ) (A : Wire) (I : Type)
    (F : Guard (Fintype I)) (L : Guard (Address I))
    (G : Guard (Node m I)) (σ : Guard (I ↪ Fin m)) (x : Frame m)
    (h : @Valid m I L.spec F.spec x σ.spec G.spec)
    (Z : Guard (Code A (Point d)))
    (Q : Guard (Desk A m (Channel p) Unit (count (@Node.area m I F.spec G.spec))))
    (t : ℕ) (z : EC Z.spec c t) (a : Station Q.spec c t) (j : Fin m)
    (hb : Budget c t s 0 N)
    {K : Type} [Field K] [DecidableEq K] (w : K → ℕ) (v : Online.Storage A K) :=
  letI := F.spec
  letI := L.spec
  (leafFF hd f z y a h j s hb.low hb.base).run w v

@[noinline,nospecialize] def atLeaf (hd : 15 ≤ d) (g : Guard (Engine d m (Channel p))) (f : Runner g.spec c)
    (y : Channel p) (s : ℕ) (A : Wire) (I : Type)
    (F : Guard (Fintype I)) (L : Guard (Address I))
    (G : Guard (Node m I)) (σ : Guard (I ↪ Fin m)) (x : Frame m)
    (h : @Valid m I L.spec F.spec x σ.spec G.spec)
    (Z : Guard (Code A (Point d)))
    (Q : Guard (Desk A m (Channel p) Unit (count (@Node.area m I F.spec G.spec))))
    (t : ℕ) (z : EC Z.spec c t) (a : Station Q.spec c t) (j : Fin m)
    (hb : Budget c t s 0 N) :
    letI := F.spec
    letI := L.spec
    FF' (Secant.leaf g.spec Z.spec G.spec y Q.spec j hd s) (signals σ.spec)
      (OnlinePile.charge c t s) (4000000*m+t+720) := by
  letI := F.spec
  letI := L.spec
  exact ⟨runLeaf hd g f y s A I F L G σ x h Z Q t z a j hb,
    (leafFF hd f z y a h j s hb.low hb.base).ok,
    (leafFF hd f z y a h j s hb.low hb.base).same⟩

end Rank2.OnlineSecant

