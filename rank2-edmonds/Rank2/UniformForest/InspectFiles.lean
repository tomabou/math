import Rank2.UniformForest.InspectSupply
import Rank2.Auto.Emit

/-! Reading or extending the lane registers takes constant overhead.
The row and column dictionaries are used only by arithmetic operations
that actually inspect those tables. -/
set_option autoImplicit false
namespace Rank2.UniformForest
open Forest Online Circuit Epoch
namespace Inspect

variable {n m p d c t b w k z u a h : ℕ}
    {K : Type} [Field K] [DecidableEq K] {A : Wire}
    {f : Rates} {j : Design m n p} {s : Lane m p}
    {r : Registers A s d n} {q : Meso.Delay.Handler m n p s.delay}
    {y : Sight A s.Y}


structure Files (r : Registers A s d n) (c a : ℕ) where
  grid : EC r.grid c a
  point : EC r.point c a
  held : EC r.held c a
  probe : EC r.probe c a
  earlier : EC r.earlier c a
  live : EC r.live c a
  saved : EC r.saved c a
  main : EC r.main c a
  west : EC r.west c a
  old : EC r.old c a
  baseR : EC r.baseR c a
  cache : EC r.cache c a
  right : EC r.right c a
  cloth : EC r.cloth c a

namespace Files

@[macro_inline] def pull {B : Wire} {q : Code B A}
    (v : Files r c a) (e : EC q c b) : Files (r.pull q) c (b+a+1) where
  grid := e.seq v.grid
  point := e.seq v.point
  held := e.seq v.held
  probe := e.seq v.probe
  earlier := e.seq v.earlier
  live := e.seq v.live
  saved := e.seq v.saved
  main := e.seq v.main
  west := e.seq v.west
  old := e.seq v.old
  baseR := e.seq v.baseR
  cache := e.seq v.cache
  right := e.seq v.right
  cloth := e.seq v.cloth

@[macro_inline] def mono {c' a' : ℕ} (v : Files r c a) (hc : c ≤ c') (ha : a ≤ a') :
    Files r c' a' where
  grid := v.grid.mono hc ha
  point := v.point.mono hc ha
  held := v.held.mono hc ha
  probe := v.probe.mono hc ha
  earlier := v.earlier.mono hc ha
  live := v.live.mono hc ha
  saved := v.saved.mono hc ha
  main := v.main.mono hc ha
  west := v.west.mono hc ha
  old := v.old.mono hc ha
  baseR := v.baseR.mono hc ha
  cache := v.cache.mono hc ha
  right := v.right.mono hc ha
  cloth := v.cloth.mono hc ha

@[macro_inline] def access (s : Lane m p) (d n c : ℕ) :
    Files (Registers.access s d n) c 16 := by
  constructor <;> unfold Registers.access <;> dsimp <;> emit_ec

@[macro_inline] def store (v : Files r c a) :
    EC r.store c (14*a+13) := by
  unfold Registers.store
  refine (v.grid.pair (v.point.pair v.held) |>.pair
    ((v.probe.pair v.earlier).pair (v.live.pair v.saved)) |>.pair
    ((v.main.pair (v.west.pair v.old)).pair
      ((v.baseR.pair v.cache).pair (v.right.pair v.cloth)))).mono le_rfl ?_
  omega

end Files
end Inspect
end Rank2.UniformForest

