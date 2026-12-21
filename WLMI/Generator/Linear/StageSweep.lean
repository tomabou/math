import WLMI.Generator.Basic.StageFallback
import WLMI.Generator.Basic.StageBlocks

/-! # Generating generalized inverses and all four recursive calls -/

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

stage_code WLMI.Gauss.times
stage_code WLMI.Gauss.fill
stage_code WLMI.Gauss.cell
stage_code WLMI.Gauss.subCode
stage_code WLMI.Gauss.zeroCode
stage_fixed WLMI.Gauss.atCode [s]
stage_code WLMI.Gauss.minus
stage_fixed WLMI.Gauss.offsetCode [s]
stage_code WLMI.Gauss.addCode
stage_code WLMI.Gauss.plus
stage_code WLMI.Gauss.eyeCode
stage_fixed WLMI.Gauss.partCode [s,t]
stage_fixed WLMI.Gauss.placeCode [s,t]
stage_code WLMI.Gauss.residualCode
stage_record WLMI.Gauss.Engine
stage_code WLMI.Gauss.small
stage_code WLMI.Gauss.Engine.loosen
stage_fixed WLMI.Gauss.updateCode [s,u]
stage_code WLMI.Gauss.double
