import WLMI.Generator.Weights.StageOutliers
import WLMI.Generator.Search.StageFlow
import WLMI.Recursion.SkinDense
import WLMI.Recursion.SkinTools

/-! # Generating the return from a paired instance to the original matrices -/

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

stage_code WLMI.Skin.decodeCode
stage_code WLMI.Skin.Final.initCode
stage_code WLMI.Skin.Final.widenCode
stage_record WLMI.Skin.Final.Candidate
stage_code WLMI.Skin.Final.startCode
stage_code WLMI.Skin.Split.beginMsgCode
stage_code WLMI.Skin.Split.saveCode
stage_code WLMI.Skin.Split.againMsgCode
stage_code WLMI.Skin.Split.twice
stage_code WLMI.Skin.Final.submitOne
stage_code WLMI.LV.Jet.back
stage_record WLMI.Skin.Split.Tools
stage_code WLMI.Skin.Split.restore
stage_code WLMI.Skin.Split.afterCode
stage_code WLMI.Skin.Split.runCut
stage_code WLMI.Skin.Split.askCode
stage_code WLMI.Skin.Split.prep
stage_code WLMI.Skin.Split.openStage
stage_code WLMI.Skin.Split.terminal
stage_code WLMI.Skin.Split.lifeCode
stage_code WLMI.Skin.Split.recordForCode
stage_code WLMI.Skin.Split.joinCode
stage_code WLMI.Skin.Split.againCode
stage_code WLMI.Skin.Split.backupD
stage_code WLMI.Skin.Split.lastCodeD
stage_code WLMI.Skin.Split.offerToCode
stage_code WLMI.Skin.Split.report
stage_code WLMI.Skin.Split.finish
stage_code WLMI.Skin.Split.fromZero
stage_code WLMI.Skin.Split.paintCode
stage_code WLMI.Skin.Split.viewCode
stage_code WLMI.Skin.Split.messageCode
stage_code WLMI.Skin.Split.expand
