import WLMI.Generator.Basic.StageMany
import WLMI.Generator.Search.StageSum

/-! # Generating masked-sum trees and comparisons with a tie breaker -/

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

stage_record WLMI.Sketch.Interface
stage_record WLMI.Sketch.Forest
stage_code WLMI.Sketch.Interface.zero
stage_code WLMI.Sketch.detectCode
stage_code WLMI.Sketch.singleton
stage_code WLMI.Sketch.addCode
stage_code WLMI.Sketch.Forest.limit
stage_code WLMI.Sketch.nodeCode
stage_code WLMI.Sketch.buildCode
stage_code WLMI.Sketch.editCode
stage_code WLMI.Sketch.seekCode
stage_code WLMI.Sketch.combine
stage_record WLMI.Ordering.Comparator
stage_code WLMI.Ordering.compareAt
stage_code WLMI.Ordering.chooseCode
stage_code WLMI.Ordering.stepCode
stage_code WLMI.Ordering.mergeCode
stage_record WLMI.Ordering.Routine
stage_code WLMI.Ordering.singleton
stage_code WLMI.Ordering.Routine.loosen
stage_code WLMI.Ordering.combine
