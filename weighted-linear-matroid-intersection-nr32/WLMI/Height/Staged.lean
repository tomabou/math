import WLMI.Height.DropWide
import WLMI.Generator.Weights.StageFlagOps
import WLMI.Generator.Search.StageThree
import WLMI.Generator.Basic.StageMany

/-! # Staged generation of the protected recursive calls -/
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

stage_code WLMI.Height.Test.zeroCode
stage_code WLMI.Height.Test.familyCode
stage_code WLMI.Height.Local.blank
stage_code WLMI.Height.Local.completeCode
stage_code WLMI.Height.Local.filteredCode
stage_code WLMI.Height.Local.noteCode
stage_code WLMI.Height.Local.dReplyCode
stage_code WLMI.Height.Local.denseCall
stage_code WLMI.Height.Test.imageCode
stage_code WLMI.Height.Test.checkedCode
stage_code WLMI.Height.Test.rankCode
stage_code WLMI.Height.Test.upperCode
stage_code WLMI.Height.Test.blueIdCode
stage_code WLMI.Height.Test.blueCode
stage_code WLMI.Height.Test.inverseCode
stage_code WLMI.Height.Test.downDenseCode
stage_code WLMI.Height.Test.denseCode
stage_code WLMI.Height.Test.upDenseCode
stage_code WLMI.Height.Test.comboCode
stage_code WLMI.Height.Test.listsCode
stage_code WLMI.Height.Test.plannedCode
stage_code WLMI.Height.Test.diagCode
stage_code WLMI.Height.Test.spotsCode
stage_code WLMI.Height.Test.checkCode
stage_code WLMI.Height.Test.wideCode
stage_code WLMI.Height.Test.upWideCode
stage_code WLMI.Height.Test.startRankCode
stage_code WLMI.Height.Test.downWideCode
stage_code WLMI.Height.Test.keepRankCode
stage_code WLMI.Height.Test.keepWideCode
stage_code WLMI.Height.Test.resume
stage_code WLMI.Height.Test.bind
stage_code WLMI.Height.Test.tagCode
stage_code WLMI.Height.Test.retain
stage_code WLMI.Height.Test.sendDCode
stage_code WLMI.Height.Test.replyDCode
stage_code WLMI.Height.Test.sendWCode
stage_code WLMI.Height.Test.replyWCode
stage_code WLMI.Height.Test.finishWCode
stage_code WLMI.Height.Test.roundD
stage_code WLMI.Height.Test.roundW
stage_code WLMI.Height.Local.pass
stage_code WLMI.Height.Local.savedCode
stage_code WLMI.Height.Local.wideCall
