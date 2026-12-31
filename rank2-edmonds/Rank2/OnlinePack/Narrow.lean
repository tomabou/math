import Rank2.OnlinePack.Guide
import Rank2.OnlinePack.Path

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlinePack
open Online Online.Ordinal
open Forest Forest.Circuit Forest.Circuit.Palette Code OnlineAssets
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable {s u v t p r : ℕ} {q : Desk A m (Channel p) T s} {f : Code A (Point s)}
     {E : Engine d m (Channel p)} {Y : Tool m s (Channel p)} {Z : Code A (Point d)}

variable {U V : Support m} {x y : UniformForest.Road m}

@[macro_inline] def atCount {W : ℕ → Type 1} (h : x.Fits U) (f : ∀ n, W n) :
    W (count U) := Eq.mp (congrArg W h.card) (f x.size)

namespace Station

@[macro_inline] def narrow {q : Desk A m (Channel p) T (count V)} (e : Station q c t)
    (a : x.Fits U) (b : y.Fits V) (h : Inside U V) :
    Station (q.narrow h) c t := by
  unfold Desk.narrow
  rw [← Path.sub_eq a b h]
  exact e.restrict _

@[macro_inline] def moveAt {q : Desk A m (Channel p) T (count U)} (e : Station q c t)
    (a : x.Fits U) {g : Code A (Point m)} (w : EC g c b) (f : Runner E c)
    (hc : 2*t+b+2048 ≤ c) :
    EC (q.slide (Component.points U) g (E.jump (count U))) c (8260+t) :=
  (atCount (W:=fun i => ∀ q : Guard (Desk A m (Channel p) T i), Station q.spec c t →
      ∀ σ : Fin i ↪ Fin m, EC (q.spec.slide σ g (E.jump i)) c (8260+t))
    a (fun i _ e σ => e.move σ w (f.jump i) hc)
      (Guard.wrap q) (by rw [Guard.spec_wrap];exact e) (Path.inject a)).adjust
        (by rw [Guard.spec_wrap,Path.inject_eq])

end Station

end Rank2.OnlinePack

