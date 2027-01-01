import WLMI.Generator.Weights.StagePlan
import WLMI.Weights.DenseCall

/-! # Generating the fitting routine for one recursive call -/

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

stage_code WLMI.Flag.testCode
stage_code WLMI.Flag.toFit
stage_code WLMI.Flag.maxR
stage_code WLMI.Flag.askCode
stage_code WLMI.Flag.prepCode
stage_code WLMI.Flag.bypassCode
stage_code WLMI.Flag.afterCode
stage_code WLMI.Flag.undoCode
stage_code WLMI.Flag.recordForCode
stage_code WLMI.Flag.terminal
stage_code WLMI.Flag.joinCode
stage_code WLMI.Flag.againCode
stage_code WLMI.Flag.backupD
stage_code WLMI.Flag.lastCodeD
stage_code WLMI.Flag.planInput
stage_code WLMI.Flag.offerToCode
stage_code WLMI.Flag.finish
stage_code WLMI.Flag.fromZero
stage_fixed WLMI.Flag.Tiers.glass [F]
stage_fixed WLMI.Flag.Tiers.Pool.gl [F]
