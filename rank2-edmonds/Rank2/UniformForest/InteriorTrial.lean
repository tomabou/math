import Rank2.UniformForest.InteriorFeed
import Rank2.UniformForest.InspectScan

set_option autoImplicit false
namespace Rank2.UniformForest.Interior
open Forest Forest.Circuit Online Internal.Bundle

variable {m n p d k c b t w a f₀ : ℕ} {A : Wire}
    {K : Type} [Field K] [DecidableEq K]
    {Y : Memory m p} {r : Road m} {B : Support m}
    {σ : Fin k ↪ Fin m} {T : Tree B} {e : Covers σ B}
    {U : Inner.FullTree k} {Z : Code A (Point d)}
    {q : Circuit.Reader A (Key m (Channel p) Unit)}

open OnlineLocal
variable {D : Code A (Mat (Line k) (Line k))}
    {Q : Internal.Decision.Solver d k}

@[macro_inline] def test (a₀ : Fin k → Fin k)
    (ha : a₀=(Component.subTree T e).parent) (x : Reader q c b)
    (z : EC Z c a) (u : EC D c w) (d₀ : EC Q c t)
    (hc : b+256 ≤ c) :
    EC (Inner.test Z q T e D Q) c (a+w+t+2*price k+72) := by
  exact ((fetch x z σ Board.live u hc).seq
    ((feed d a₀ ha (by omega)).seq d₀)).pad (by omega)

open Epoch
variable {f : Rates} {j : Design m n p} {X : Assets f d m p} {s : Lane m p}
    {r₀ : Registers A s d n} {M : Meso.Delay.Handler m n p s.delay}

def trialCost (m a t : ℕ) := a+(a+t+1)+t+2*price m+72

@[macro_inline] def direct (v : OnlineAssets.Program X c t)
    (x : Inspect.Files r₀ c a) (w : OnlineDelay.Access M c t)
    (hk : k ≤ m) (T : Tree B) (e : Covers σ B)
    (a₀ : Fin k → Fin k) (ha : a₀=(Component.subTree T e).parent)
    (hc : Inspect.required t a+256 ≤ c) :
    EC (Inner.test r₀.grid (r₀.depot M).base T e
      (.seq r₀.held (M.part (2*k) _ _ (atLine σ) (atLine σ)))
      (X.jobs k hk).tell) c (trialCost m a t) := by

  have hc₀ : Listing.fee (Line k) ≤ 32 := by change 3 ≤ 32;decide
  let part := w.part (2*k) _ _ hc₀ hc₀ (atLine σ) (atLine σ)
  exact (test a₀ ha (x.base w (by unfold Inspect.required at hc;omega)) x.grid (x.held.seq part) (v.jobs k hk).tell
    hc).pad (by have := price_mono hk;unfold trialCost;omega)

@[macro_inline] def trial (v : OnlineAssets.Program X c t)
    (x : Inspect.Files r₀ c a) (w : OnlineDelay.Access M c t)
    (l : Queue.Layout Y) (o : Queue.Ref Y)
    (hc : Inspect.required t a+256 ≤ c) :
    EC (Inner.test r₀.grid (r₀.depot M).base (Y.forest.tree o.idx)
      (Component.points_cover _) (r₀.square M (Y.forest.set o.idx))
      (X.jobs _ (Charge.count_le _)).tell) c (trialCost m a t) :=
  Eq.mp (adapt (l.fits o) (fun i σ e =>
      ∀ hi : i ≤ m, EC (Inner.test r₀.grid (r₀.depot M).base (Y.forest.tree o.idx) e
        (.seq r₀.held (M.part (2*i) _ _ (atLine σ) (atLine σ)))
        (X.jobs i hi).tell) c (trialCost m a t)))
    (fun hi => direct v x w hi (Y.forest.tree o.idx) (covers (l.fits o))
      (parent l.physical (l.road o)) (parent_eq l o) hc) (Charge.count_le _)

end Rank2.UniformForest.Interior
