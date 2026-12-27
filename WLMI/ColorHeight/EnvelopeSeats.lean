import WLMI.ColorHeight.EnvelopeOps
import WLMI.ColorHeight.GuardWarm
import WLMI.ColorHeight.GuardFar

/-! # Polynomial bounds for the copanel and reduced input -/
noncomputable section
namespace WLMI.ThreadBits.Digits
open WLMI.Flag.Tiers WLMI.Skin
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

namespace Cap
variable {f g p : Sample → ℕ}

theorem basis (h : Cap f) (v : Cap g) : Cap fun x => Seats.basisCost x.C (f x) (g x) := by
  unfold Seats.basisCost
  cap_bound

theorem front (h : Cap f) (v : Cap g) : Cap fun x => Seats.frontCost x.C (f x) (g x) := by
  unfold Seats.frontCost
  cap_bound

theorem base (F : Sharp) (h : Cap f) (v : Cap g) :
    Cap fun x => Seats.baseFee x.C (s:=1000) (d:=251) F (f x) (g x) := by
  unfold Seats.baseFee Wide.queryFee
  cap_cost
end Cap

theorem sideCap : Cap fun x => Seats.sideCost x.C x.n x.r x.i x.b := by
  unfold Seats.sideCost
  dsimp only
  repeat' (with_reducible (first | cap_atoms | cap_op | apply Cap.front | apply Cap.basis))

macro "cap_seats" : tactic => `(tactic|
  repeat' (with_reducible (first | cap_atoms | cap_op | cap_form | apply Cap.front | apply Cap.basis | apply Cap.base | exact sideCap)))

theorem tableauCap : Cap fun x => Seats.tableauCost x.C x.n x.r x.i x.b := by
  unfold Seats.tableauCost Seats.tableCost
  cap_seats

theorem preparationCap (F : Sharp) : Cap fun x => Warm.preparation x.C F x.n x.r x.i x.b := by
  unfold Warm.preparation Seats.prepareFee
  cap_seats

theorem baseCap : Cap fun x => LongRun.base x.C x.n x.r x.i x.b := by
  unfold LongRun.base Seats.spaceCost
  cap_seats

end WLMI.ThreadBits.Digits
