import Rank2.UniformForest.InteriorJobs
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
    (e : EC z.spec.Z c t) (x : EC z.spec.q.center c t)
    (l : Layout z.spec.Y) (o : Report z.spec.Y)
    (u : Lists l o) (v : Book o) (pin : Pins z.spec.X)
    (hd : 15 ≤ d) (hc : 65536+4*t ≤ c)
    (ha : t+2*levels m+48 ≤ c)

set_option maxHeartbeats 260000 in
@[noinline,nospecialize] def generate :=
  Items.jobs u v pin hd e x hc ha

end Binder
end Rank2.UniformForest.Interior
