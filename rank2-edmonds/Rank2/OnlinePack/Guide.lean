import Rank2.OnlinePack.Jump
import Rank2.OnlineLocal.Guard

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlinePack
open Online Online.Ordinal
open Forest Forest.Circuit Forest.Circuit.Palette Code OnlineAssets
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable {s u v t p r : ℕ} {q : Desk A m (Channel p) T s} {f : Code A (Point s)}
     {E : Engine d m (Channel p)} {Y : Tool m s (Channel p)} {Z : Code A (Point d)}

variable {g : Code A (Point m)}

@[noinline,nospecialize] def slideEval (q : Guard (Desk A m (Channel p) T s))
    (y : Guard (Tool m s (Channel p))) (g : Guard (Code A (Point m))) 
    (e : Station q.spec c t) (σ : Fin s ↪ Fin m) (f : EC g.spec c b)
    (u : Tools y.spec c) (hc : 2*t+b+2048 ≤ c)
    {K : Type} [Field K] [DecidableEq K] (h : K → ℕ) (x : Online.Storage A K) :=
  (e.slide σ f u hc).run h x

@[noinline,nospecialize] def guide (q : Guard (Desk A m (Channel p) T s))
    (y : Guard (Tool m s (Channel p))) (g : Guard (Code A (Point m)))
    (e : Station q.spec c t) (σ : Fin s ↪ Fin m) (f : EC g.spec c b)
    (u : Tools y.spec c) (hc : 2*t+b+2048 ≤ c) :
    EC (q.spec.slide σ g.spec y.spec) c (8260+t) where
  run h x := slideEval q y g e σ f u hc h x
  ok := fun h _ _ hx => (e.slide σ f u hc).ok h hx
  same := fun h l x => (e.slide σ f u hc).same h l x

@[macro_inline] def Station.move (e : Station q c t) (σ : Fin s ↪ Fin m) (f : EC g c b)
    (u : Tools Y c) (hc : 2*t+b+2048 ≤ c) : EC (q.slide σ g Y) c (8260+t) :=
  Guard.call (P:=fun q => Station q c t → EC (q.slide σ g Y) c (8260+t))
    (fun z e => Guard.call (P:=fun y => Tools y c → EC (z.spec.slide σ g y) c (8260+t))
      (fun y u => Guard.call (P:=fun g => EC g c b → EC (z.spec.slide σ g y.spec) c (8260+t))
        (fun g f => guide z y g e σ f u hc) g f) Y u) q e

end Rank2.OnlinePack

