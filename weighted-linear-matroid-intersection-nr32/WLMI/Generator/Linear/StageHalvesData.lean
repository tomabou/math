import WLMI.Generator.Linear.StageHalves

/-! # Generating the merge and extraction of column representatives -/

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

stage_code WLMI.Model.Build.emit
stage_code WLMI.Reduce.Sort.cmpIndex
stage_code WLMI.Reduce.Sort.cmpCode
stage_code WLMI.Reduce.Sort.compareAt
stage_code WLMI.Reduce.Sort.chooseCode
stage_code WLMI.Reduce.Sort.fetchCode
stage_code WLMI.Reduce.Sort.stepCode
stage_code WLMI.Reduce.Sort.mergeCode
stage_record WLMI.Reduce.Sort.Routine
stage_code WLMI.Reduce.Sort.combine
stage_code WLMI.Reduce.Sort.Routine.loosen
stage_code WLMI.Reduce.Sort.singleton
stage_record WLMI.Fast.TreeCost
stage_code WLMI.Fast.singleton
stage_code WLMI.Fast.TreeCost.limit
stage_code WLMI.Fast.nodeCode
stage_code WLMI.Fast.editCode
stage_code WLMI.Fast.buildCode
stage_code WLMI.Fast.combine
