import WLMI.Generator.Weights.StageLongSolve

/-! # Generating addresses and small circuit descriptions for the thin product -/

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

stage_code WLMI.Design.addrCode
stage_code WLMI.Design.vectorIn
stage_code WLMI.Design.vector
stage_code WLMI.Design.cycleIn
stage_code WLMI.Design.cycle
stage_code WLMI.Design.headIn
stage_code WLMI.Design.seedCode
