import WLMI.Generator.StageBook

/-! # Generating the three scalar trials, both objectives and the cutoff -/

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

stage_code WLMI.Uniform.byRadix
stage_code WLMI.Uniform.byMix
stage_fixed WLMI.Uniform.single [Q]
stage_fixed WLMI.Uniform.goalTrial [Q,i]
stage_fixed WLMI.Uniform.bothGoals [Q]
