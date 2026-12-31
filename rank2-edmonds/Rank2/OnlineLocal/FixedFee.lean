import Rank2.OnlineLocal.Execute
import Rank2.Supply.Width

/-! The multiplier is linear in the subroutine prices and in
the heights of two sparse address trees. The number of possible
states is immaterial. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal
open Online Local Local.History

theorem packet_le {k : ℕ} (hk : 0 < k) : capacity k ≤ width k := by
  unfold capacity width
  rw [Nat.mul_assoc, ←pow_succ]
  change 2*k^3 ≤ 64*k^4
  have := Nat.pow_le_pow_right hk (show 3 ≤ 4 by decide)
  omega

set_option maxHeartbeats 900000 in
theorem fixed_fee {m k c b u : ℕ} (hk : 0 < k)
    (hA : price (7*m+1) ≤ u) (hB : price (2*width k) ≤ u) :
    Launch.priceCode m k c b ≤ 100000 + 128*c + 128*b + 1024*u := by
  have h₀ := (price_mono (show 2*m ≤ 7*m+1 by omega)).trans hA
  have h₁ := (price_mono (show m ≤ 7*m+1 by omega)).trans hA
  have h₂ : k^2 ≤ width k := Improve.slots_ge hk
  have h₃ := (price_mono (show 2*k^2 ≤ 2*width k by omega)).trans hB
  have h₄ := (price_mono (show k^2 ≤ 2*width k by omega)).trans hB
  have h₅ := (price_mono (show width k ≤ 2*width k by omega)).trans hB
  have h₆ := (price_mono (packet_le hk)).trans h₅
  simp only [
    Registration.fee, Registration.extra, Registration.batchFee, Series.siteFee,
    Series.priceRow, Series.readExtra, Series.chaseFee, Series.firstFee,
    Series.singleFee, Series.singleExtra, Series.leastFee, Series.leastExtra,
    Series.seeExtra, Series.scanFee, Visit.logCost, Visit.chargeOne,
    Visit.walkFee, Visit.passFee, Visit.hitFee, Visit.hitExtra,
    Visit.visitFee, Visit.visitExtra, Visit.banCost, Visit.judgeFee,
    Visit.examineFee, Visit.examineExtra, Visit.collideFee, Visit.collideExtra,
    Visit.recoverFee, Visit.recoverExtra, Visit.inputExtra, Visit.joinFee,
    Visit.joinExtra, Visit.packetExtra, Visit.coupleExtra, Visit.contactFee,
    Visit.pairExtra, Visit.contactExtra, Visit.entryCost, Visit.overhead,
    Visit.askCost, Visit.growthCost, Visit.testCost, Visit.finalCost,
    Visit.storeExtra, Visit.freeFee, Visit.freeExtra, Visit.yardFee,
    Visit.searchFee, Visit.advanceCost, Selector.fee, Selector.narrowFee,
    DeltaRun.bankFee, Exit.fee, Register.fee, Register.allowance,
    LensRun.endFee, LensRun.seekCost, LensRun.lookExtra, LensRun.scanCost,
    LensRun.fee, LensRun.pointFee, LensRun.stageFee, LensRun.meterFee,
    LensRun.questionFee, LensRun.checkFee, Stock.pay, Stock.askFee,
    Stock.askExtra, Fusion.changeFee, Session.overhead, Session.fee,
    Session.extra, Launch.allowance, Launch.priceCode, Launch.fee,
    Assign.readFee, Assign.fee, Assign.pairFee, Assign.linksFee,
    Assign.issueFee, Assign.publishFee, toll, packet]
  omega

end Rank2.OnlineLocal
