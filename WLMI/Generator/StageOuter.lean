import WLMI.Generator.StageGrant
import WLMI.Trials.DirectTheorem

/-! # Generating column restriction, global certification and rectangular reductions -/

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

stage_fixed WLMI.Reduce.expandCode [F]
stage_fixed WLMI.Reduce.certifyCode [F]
stage_code WLMI.Reduce.maskSource
stage_fixed WLMI.Reduce.restrictRandomCode [F]
stage_fixed WLMI.Reduce.attemptCode [F]
stage_fixed WLMI.Reduce.attempt [F]
stage_code WLMI.Reduce.blockSorter
stage_fixed WLMI.Reduce.trial [F]
stage_fixed WLMI.Reduce.program [F]
stage_code WLMI.LV.merge
stage_code WLMI.Tall.squeezeCode
stage_code WLMI.Tall.pieceCode
stage_code WLMI.Tall.stepCode
stage_code WLMI.Tall.summaryCode
stage_code WLMI.Tall.inputsCode
stage_code WLMI.Tall.extraCode
stage_code WLMI.Tall.outputsCode
stage_record WLMI.Model.Param
stage_code WLMI.Scalar.basisCode
stage_code WLMI.Uniform.packCode
stage_code WLMI.Uniform.nudgeCode
stage_code WLMI.Uniform.mixCode
stage_code WLMI.Uniform.randomCode
stage_code WLMI.Uniform.unitCode
stage_code WLMI.Uniform.injectCode
stage_code WLMI.Uniform.clearCode
stage_code WLMI.Uniform.diffCode
stage_code WLMI.Uniform.nullCode
stage_code WLMI.Uniform.symbolsCode
stage_code WLMI.Uniform.mapTableCode
stage_code WLMI.Uniform.recordCode
stage_code WLMI.Uniform.adjustCode
stage_code WLMI.Uniform.matrixCode
stage_code WLMI.Uniform.equationCode
stage_code WLMI.Uniform.actCode
stage_code WLMI.Uniform.timesCode
stage_code WLMI.Uniform.invertCode
stage_code WLMI.Uniform.dynamic
stage_code WLMI.Uniform.prepareCode
stage_code WLMI.Uniform.verdict
stage_code WLMI.Uniform.screen
stage_code WLMI.Uniform.mixTape
stage_fixed WLMI.Border.init [u]
stage_code WLMI.Uniform.certain
stage_code WLMI.Tall.blankCode
stage_code WLMI.Tall.emptyRun
stage_fixed WLMI.Tall.reduceCode [Q]
