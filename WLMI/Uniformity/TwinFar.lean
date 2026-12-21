import WLMI.Blocking.FarPublish

/-! # Field independence of the adaptive iteration and its digit routine -/

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

mirror_code WLMI.Rounds.branchCode
mirror_code WLMI.Rounds.outputCode
mirror_code WLMI.Rounds.after
mirror_code WLMI.Rounds.openingCode
mirror_code WLMI.Rounds.before
mirror_code WLMI.Rounds.process
mirror_code WLMI.Rounds.test
mirror_code WLMI.Rounds.iterate
mirror_code WLMI.Far.plantCode
mirror_code WLMI.Far.enter
mirror_code WLMI.Far.exitCode
mirror_code WLMI.Far.digit
mirror_record WLMI.Far.Refiner
mirror_code WLMI.Far.keep
mirror_code WLMI.Far.refiner
mirror_code WLMI.Far.distribute
mirror_code WLMI.Far.one
mirror_code WLMI.Far.digits
mirror_code WLMI.Far.feedCode
mirror_code WLMI.Far.payout
mirror_code WLMI.Far.publish
