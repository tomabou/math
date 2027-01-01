import WLMI.ColorHeight.ClockTactic
import WLMI.ColorHeight.GuardDense
import WLMI.ColorHeight.GuardWarm
import WLMI.ColorHeight.GuardFar

/-! # Polynomial clocks for all three digit methods -/
noncomputable section
namespace WLMI.ThreadBits.Digits
open WLMI.Flag.Tiers
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

theorem denseClock (M : MM.Shapes) (S : MM.Square) :
    Cap fun x => Normal.bill M S x.n (samples x.L) (digits x.L) := by
  clock_bound

theorem warmClock (F : Sharp) (Z : Spine.Supply) :
    Cap fun x => span x.n (Warm.bill F Z x.n x.r (samples x.L)) (digits x.L) := by
  clock_bound

theorem farClock (F : Sharp) :
    Cap fun x => RealTime.priceBill (LongRun.bill F x.n x.r (samples x.L)) (digits x.L) := by
  clock_bound

end WLMI.ThreadBits.Digits
