import Rank2.UniformForest.InteriorPack
import Rank2.UniformForest.BalancedRetain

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

structure Binder (A : Wire) (m d p : ℕ) where
  Z : Code A (Point d)
  q : Depot A m (Channel p) Unit
  Y : Memory m p
  X : Pointers Y.forest.active p
  g : Inner.Catalogue d m

namespace Binder
variable (z : Guard (Binder A m d p))
    (h : ∀ k hk, OnlineAssets.Service (z.spec.g k hk) c t)
    (v : Reader z.spec.q.base c a) (e : EC z.spec.Z c b)
    (l : Layout z.spec.Y) (o : Report z.spec.Y)
    (u : Lists l o) (x : Pins z.spec.X)
    (hc : a+4096 ≤ c)

variable (i : Participant o)

set_option maxHeartbeats 260000 in
@[noinline,nospecialize] def single
    (f : K → ℕ) (y : Storage A K) :=
  (Crate.compile h v e u x hc i).run f y

@[noinline,nospecialize] def unit :
    FF (Inner.constructors z.spec.Z z.spec.q z.spec.g z.spec.Y.forest
      o.view.reply.chosen (o.view.columns z.spec.X) (which i))
      (c+3) (searchCost m b t) where
  run f y := single z h v e l o u x hc i f y
  ok := (Crate.compile h v e u x hc i).ok
  same := (Crate.compile h v e u x hc i).same
@[macro_inline] def gather (h : ∀ k hk, OnlineAssets.Service (z.spec.g k hk) c t)
    (v : Reader z.spec.q.base c a) (e : EC z.spec.Z c b)
    (l : Layout z.spec.Y) (o : Report z.spec.Y)
    (u : Lists l o) (x : Pins z.spec.X)
    (hc : a+4096 ≤ c) :
    FF' (Inner.pack z.spec.Z z.spec.q z.spec.g z.spec.Y.forest o.view.reply.chosen
      (o.view.columns z.spec.X)) (Crate.view (o:=o) A) (c+3) (Crate.budget m b t) :=
  (Balanced.saved (f:=Inner.constructors z.spec.Z z.spec.q z.spec.g z.spec.Y.forest
    o.view.reply.chosen (o.view.columns z.spec.X))
    (γ:=(fun _ => id : ∀ i, Proofs o i → Proofs o i))
    (Crate.plan u) (Crate.length o) (unit z h v e l o u x hc))

set_option maxHeartbeats 250000 in
@[noinline,nospecialize] def run
    (f : K → ℕ) (y : Storage A K) :=
  (gather z h v e l o u x hc).run f y

@[noinline,nospecialize] def packed :
    FF' (Inner.pack z.spec.Z z.spec.q z.spec.g z.spec.Y.forest o.view.reply.chosen
      (o.view.columns z.spec.X)) (Crate.view (o:=o) A) (c+3) (Crate.budget m b t) where
  run f y := run z h v e l o u x hc f y
  ok := (gather z h v e l o u x hc).ok
  same := (gather z h v e l o u x hc).same
end Binder

end Rank2.UniformForest.Interior
