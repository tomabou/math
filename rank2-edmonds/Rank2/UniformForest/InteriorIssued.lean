import Rank2.UniformForest.InteriorBook

set_option autoImplicit false
namespace Rank2.UniformForest.Interior
open Forest Forest.Circuit Online Internal.Bundle

variable {m n p d k c b t w a f₀ : ℕ} {A : Wire}
    {K : Type} [Field K] [DecidableEq K]
    {Y : Memory m p} {r : Road m} {B : Support m}
    {σ : Fin k ↪ Fin m} {T : Tree B} {e : Covers σ B}
    {U : Inner.FullTree k} {Z : Code A (Point d)}
    {q : Circuit.Reader A (Key m (Channel p) Unit)}

open OnlineAssets Queue

namespace Binder
variable (z : Guard (Binder A m d p))
    (h : ∀ k hk, OnlineAssets.Service (z.spec.g k hk) c t)
    (v : Reader z.spec.q.base c a) (e : EC z.spec.Z c a)
    (l : Layout z.spec.Y) (o : Report z.spec.Y)
    (u : Lists l o) (x : Pins z.spec.X)
    (hd : 15 ≤ d) (hc : 65536+4*a ≤ c)

set_option maxHeartbeats 270000 in
@[noinline,nospecialize] def distributed
    (f : K → ℕ) (y : Storage A K) :=
  (Book.issue h v e u x hd hc).run f y

@[noinline,nospecialize] def issue :
    FF' (Visit.issue o.view z.spec.X hd z.spec.Z z.spec.q z.spec.g)
      (Book.view (o:=o) A) (c+3) (Book.budget m t a) where
  run f y := distributed z h v e l o u x hd hc f y
  ok := (Book.issue h v e u x hd hc).ok
  same := (Book.issue h v e u x hd hc).same
end Binder
end Rank2.UniformForest.Interior
