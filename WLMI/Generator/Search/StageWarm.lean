import WLMI.Generator.Search.StageBisect
import WLMI.Generator.Basic.StageIter

section
/-! # Generating paired greedy choices and one digit of refinement -/

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

stage_code WLMI.Spine.leftCode
stage_code WLMI.Spine.hitCode
stage_code WLMI.Spine.tryCode
stage_code WLMI.Spine.nodeCode
stage_code WLMI.Spine.decideCode
stage_code WLMI.Spine.lowerOneCode
stage_code WLMI.Spine.removeICode
stage_code WLMI.Spine.removeECode
stage_code WLMI.Spine.shelfCode
stage_code WLMI.Spine.saveCode
stage_code WLMI.Spine.unpackCode
stage_code WLMI.Spine.maskCode
stage_code WLMI.Spine.plantCode
stage_code WLMI.Spine.gridCode
stage_code WLMI.Spine.memoCode
stage_code WLMI.Spine.renewCode
stage_code WLMI.Spine.finishCode
stage_fields WLMI.Spine.Motor except [checkpoint,flush,rate]
stage_code WLMI.Spine.editCode
stage_code WLMI.Spine.commitCode
stage_code WLMI.Spine.moveCode
stage_code WLMI.Spine.popCode
stage_code WLMI.Spine.undoCode
stage_code WLMI.Spine.skipCode
stage_code WLMI.Spine.gotoCode
stage_code WLMI.Spine.missCode
stage_code WLMI.Spine.extract
stage_code WLMI.Spine.saved
stage_code WLMI.Spine.dispatch
stage_code WLMI.Spine.askCode
stage_code WLMI.Spine.stepCode
stage_code WLMI.Spine.rankingCode
stage_code WLMI.Spine.initCode
stage_code WLMI.Spine.roundCode
stage_code WLMI.Spine.phase
stage_fixed WLMI.Spine.smallB [W]
stage_fixed WLMI.Spine.middle [W]
stage_fixed WLMI.Spine.smallA [W]
stage_fixed WLMI.Spine.fullB [W]
stage_fixed WLMI.Spine.motor [W]
stage_code WLMI.Spine.layoutCode
stage_code WLMI.Spine.readyCode
stage_code WLMI.Spine.outputCode
stage_code WLMI.Spine.before
stage_code WLMI.Spine.branchCode
stage_code WLMI.Spine.after
end

section
/-! # Generating a refinement from the preceding price classes -/

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

stage_code WLMI.Spine.turn
stage_code WLMI.Spine.doneTestCode
stage_code WLMI.Spine.rounds
stage_code WLMI.Spine.exitCode
stage_code WLMI.Spine.begin
stage_code WLMI.Spine.digit
stage_code WLMI.Copanel.negCode
stage_code WLMI.Copanel.shiftCode
stage_code WLMI.Copanel.redWtCode
stage_code WLMI.Copanel.chooseCode
stage_code WLMI.Copanel.panelBuild
stage_record WLMI.Copanel.Select
stage_code WLMI.Copanel.select
stage_code WLMI.Copanel.redCode
stage_code WLMI.Copanel.blueWtCode
stage_code WLMI.Copanel.markCode
stage_code WLMI.Copanel.scoresCode
stage_code WLMI.Copanel.yCode
stage_code WLMI.Copanel.sideCode
stage_code WLMI.Copanel.taskCode
stage_code WLMI.Copanel.pickCode
stage_code WLMI.Copanel.normCode
stage_code WLMI.Copanel.prepareCode
stage_code WLMI.Copanel.westCode
stage_code WLMI.Copanel.colorsCode
stage_code WLMI.Copanel.eastCode
stage_code WLMI.Copanel.locateAll
stage_code WLMI.Copanel.kneg
stage_code WLMI.Copanel.dictionaryCode
stage_code WLMI.Copanel.splitCode
stage_code WLMI.Copanel.tableCode
stage_code WLMI.Copanel.pairCode
stage_code WLMI.Copanel.zeroedCode
stage_code WLMI.Copanel.netCode
stage_code WLMI.Copanel.startCode
stage_code WLMI.Copanel.setCode
stage_code WLMI.Copanel.priceCode
stage_code WLMI.Copanel.arrange
stage_code WLMI.Copanel.pass
stage_code WLMI.Copanel.queryCode
stage_code WLMI.Copanel.initialCode
stage_record WLMI.Copanel.Engine
stage_code WLMI.Copanel.furtherCode
stage_code WLMI.Copanel.near
stage_code WLMI.Copanel.oneDigit
end
