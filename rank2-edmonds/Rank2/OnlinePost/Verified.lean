import Rank2.OnlinePost.Update

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
namespace Rank2.OnlinePost
open Forest Forest.Epoch Forest.Circuit Online OnlineAssets OnlineSchedule
open UniformForest UniformForest.Interior
open scoped Classical


variable (d m n p c t N b : ℕ) (f : Guard Rates) (T : Guard (Assets f.spec d m p))
    (j : Guard (Design m n p)) (g : Guard (Lane m p))
    (v : Resident g.spec) (x : Movement g.spec)
    (u : Program T.spec c t) (z : Blueprint f.spec j.spec c t)
    (A : Wire) (r : Guard (Link A x.view d n))
    (old : Inspect.Files r.spec.old c 32) (parcel : EC r.spec.parcel c 32)
    (hi : g.spec.delay ≤ j.spec.block) (hn : 64*c+1024*t+1048576 ≤ N)
    (h : Proceed d x.view f.spec j.spec (64*c+1024*t+1048576) (16*t+1024) N b)

@[noinline,nospecialize] def run
    {K : Type} [Field K] [DecidableEq K]
    (hgt : K → ℕ) (y : Storage A K) :=
  (update v x u z (r:=r.spec) old parcel hi hn h).run hgt y

@[noinline,nospecialize] def updates :
    GF (r.spec.update T.spec j.spec hi) viewScene N (b+1048576*(m+t+1)) where
  run hgt y := run d m n p c t N b f T j g v x u z A r old parcel hi hn h hgt y
  ok := (update v x u z (r:=r.spec) old parcel hi hn h).ok
  same := (update v x u z (r:=r.spec) old parcel hi hn h).same

end Rank2.OnlinePost
