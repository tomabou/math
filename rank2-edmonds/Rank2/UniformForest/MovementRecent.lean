import Rank2.UniformForest.MovementBridge
set_option autoImplicit false
namespace Rank2.UniformForest.Interior
open Forest Forest.Circuit Online Internal.Bundle

variable {m n p d k c b t w a f₀ : ℕ} {A : Wire}
    {K : Type} [Field K] [DecidableEq K]
    {Y : Memory m p} {r : Road m} {B : Support m}
    {σ : Fin k ↪ Fin m} {T : Tree B} {e : Covers σ B}
    {U : Inner.FullTree k} {Z : Code A (Point d)}
    {q : Circuit.Reader A (Key m (Channel p) Unit)}
open Epoch
variable {f : Rates} {j : Design m n p} {X : Assets f d m p} {s : Lane m p}
    {r₀ : Registers A s d n} {M : Meso.Delay.Handler m n p s.delay}

open Queue UniformDense
open scoped Classical

open OnlineAssets OnlineSecant Inspect Meso Meso.Delay
namespace Movement
variable {N : ℕ} {o : Report s.Y} {e : Departure s} {Y₀ : Code A (Point m)}

structure Recent (M : Handler m n p b) (k : ℕ) (σ : Fin k ↪ Fin m) (c t : ℕ) where
  shift : EC (M.shift k σ) c t
  append : EC (Delay.append m n p b k) c 128
  probe : EC (Meso.Cache.probe n p σ) c 4

@[macro_inline] def recent (x : OnlineDelay.Access M c t)
    (u : Movement s) (z : ℕ) (hz : z=s.delay) (hc : 4096 ≤ c) :
    Recent M u.view.size u.view.perm c t := by
  refine Eq.mp (adapt u.fits (fun k σ _ => Recent M k σ c t)) ?_
  refine ⟨x.shift u.road.size (place u.road),?_,(probe n p (place u.road)).mono hc le_rfl⟩
  exact Eq.mp (congrArg (fun r => EC (Delay.append m n p r u.road.size) c 128) hz)
    ((OnlineDelay.appendEC m n p z u.road.size).mono hc le_rfl)

@[macro_inline] def carry (x : Inspect.Files r₀ c a) (y : Recent M e.size e.perm c t)
    {g : Code A (Change m n p e.size)} (v : EC g c w) :
    EC (Departure.carry r₀ e g) c (3*a+3*w+145) := by
  exact ((EC.pair ((x.held.pair v).seq y.append)
    (((v.pair x.live).seq y.probe).pair ((v.pair x.saved).seq y.probe)))).up (by omega)

abbrev nav (a t : ℕ) := 2*a+t+7

@[macro_inline] def trial (x : Inspect.Files r₀ c a) (y : Recent M e.size e.perm c t)
    (v : EC Y₀ c 1) (hc : 3*a+256 ≤ c) :
    FF (Departure.trial r₀ M e Y₀) c (nav a t) := by
  refine FF'.pad (FF'.keep (b':=0) ((x.held.pair (x.point.pair v)).seq y.shift) ?_) (by
    unfold nav;omega)
  refine FF'.branch (b:=4) (b':=3+(3+(3*(1+a+1)+3*3+145)+1)+1+1) (EC.snd.seq EC.fst) (fun _ => ?_) (fun _ => ?_) (by omega)
  · exact FF'.send (view:=id) true (EC.fst.seq v)
  exact FF'.send (view:=id) false <| (EC.fst.seq v).pair
    ((EC.snd.seq EC.snd).pair (carry (x.pull EC.fst) y (EC.snd.seq EC.snd)))

end Movement
end Rank2.UniformForest.Interior
