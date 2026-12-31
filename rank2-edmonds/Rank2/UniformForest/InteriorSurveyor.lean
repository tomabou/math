import Rank2.UniformForest.InteriorDisplace

set_option autoImplicit false
namespace Rank2.UniformForest.Interior
open Forest Forest.Circuit Online Internal.Bundle

variable {m n p d k c b t w a f₀ : ℕ} {A : Wire}
    {K : Type} [Field K] [DecidableEq K]
    {Y : Memory m p} {r : Road m} {B : Support m}
    {σ : Fin k ↪ Fin m} {T : Tree B} {e : Covers σ B}
    {U : Inner.FullTree k} {Z : Code A (Point d)}
    {q : Circuit.Reader A (Key m (Channel p) Unit)}

open OnlineAssets

structure Surveyor (A : Wire) (m d k p : ℕ) where
  Z : Code A (Point d)
  q : Circuit.Reader A (Key m (Channel p) Unit)
  B : Support m
  T : Tree B
  σ : Fin k ↪ Fin m
  cover : Covers σ B
  service : Inner.Suite d k

namespace Surveyor

variable (g : Guard (Surveyor A m d k p))
    (s : OnlineAssets.Service g.spec.service c t)
    (v : Reader g.spec.q c a) (z : EC g.spec.Z c b)
    (j : Fin p) (col : Fin k ↪ Fin m) (hcol : col = g.spec.σ)
    (parent : Fin k → Fin k) (hp : parent = (Component.subTree g.spec.T g.spec.cover).parent)
    (hk : k ≤ m) (hc : a+4096 ≤ c)

def reroute (x : Surveyor A m d k p) (col : Fin k ↪ Fin m)
    (hcol : col=x.σ) : Covers col x.B :=
  hcol.symm ▸ x.cover

@[macro_inline] def solve :
    FF (Inner.search g.spec.Z g.spec.q g.spec.T g.spec.cover j
        g.spec.service.kernel g.spec.service.showAt) (c+3) (searchCost m b t) := by
  let u := reroute g.spec col hcol
  have hv : parent = (Component.subTree g.spec.T u).parent := by subst col;exact hp
  exact (search s.kernel s.showAt u j v z parent hv hk hc).relabel
    (by subst col;rfl)

set_option maxHeartbeats 850000 in
@[noinline,nospecialize] def run
    (h : K → ℕ) (y : Storage A K) :=
  (solve g s v z j col hcol parent hp hk hc).run h y

@[noinline,nospecialize] def compiled :
    FF (Inner.search g.spec.Z g.spec.q g.spec.T g.spec.cover j
        g.spec.service.kernel g.spec.service.showAt) (c+3) (searchCost m b t) where
  run h y := run g s v z j col hcol parent hp hk hc h y
  ok := (solve g s v z j col hcol parent hp hk hc).ok
  same := (solve g s v z j col hcol parent hp hk hc).same
end Surveyor

end Rank2.UniformForest.Interior
