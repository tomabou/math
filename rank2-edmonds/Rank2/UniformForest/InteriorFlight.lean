import Rank2.UniformForest.InteriorLaunch
set_option autoImplicit false
namespace Rank2.UniformForest.Interior
open Forest Forest.Circuit Online Internal.Bundle

variable {m n p d k c b t w a f₀ : ℕ} {A : Wire}
    {K : Type} [Field K] [DecidableEq K]
    {Y : Memory m p} {r : Road m} {B : Support m}
    {σ : Fin k ↪ Fin m} {T : Tree B} {e : Covers σ B}
    {U : Inner.FullTree k} {Z : Code A (Point d)}
    {q : Circuit.Reader A (Key m (Channel p) Unit)}

open Queue OnlineAssets
namespace Binder

variable (z : Guard (Binder A m d p))
    (h : ∀ k hk, OnlineAssets.Service (z.spec.g k hk) c t)
    (v : Reader z.spec.q.base c a) (e : EC z.spec.Z c a)
    (x : EC z.spec.q.center c a)
    (l : Layout z.spec.Y) (o : Report z.spec.Y)
    (u : Lists l o) (pin : Pins z.spec.X)
    (hd : 15 ≤ d) (hc : 65536+4*a ≤ c)
    (ha : a+2*levels m+48 ≤ c)
    (E : Guard (Engine d m (Channel p)))
    (l₀ : Guard (Travel.Rules m p))
    {N scale maxTests depth : ℕ}
    (b₀ : Book o)

    (f : Finish z o hd E.spec depth maxTests l₀.spec c N w)
    (hf : c+3 ≤ N)



include hf
set_option maxHeartbeats 370000 in
@[noinline,nospecialize] def play
    (g : K → ℕ) (y : Storage A K) :=
  (travel z h v e x l o u pin hd hc ha f hf).run g y

@[noinline,nospecialize] def execute :
    FF' (Visit.travel o.view z.spec.X hd z.spec.Z z.spec.q z.spec.g E.spec depth
      maxTests l₀.spec) (Ticket.view (o:=o) A) N (allowance m t a w) where
  run g y := play z h v e x l o u pin hd hc ha E l₀ f hf g y
  ok := (travel z h v e x l o u pin hd hc ha f hf).ok
  same := (travel z h v e x l o u pin hd hc ha f hf).same

end Binder
end Rank2.UniformForest.Interior
