import WLMI.Generator.Search.StageSum
import WLMI.Generator.Search.StageRapid
import WLMI.Generator.Weights.StageQuantile
import WLMI.Uniformity.TwinWide
import WLMI.Generator.Weights.StagePlan

section
/-! # Generating the dummy columns, objective changes and certificate check -/

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

stage_code WLMI.LV.Jet.guarded
stage_fixed WLMI.Dummy.indexCode [t]
stage_fixed WLMI.Dummy.extraCode [t]
stage_fixed WLMI.Dummy.sideCode [t]
stage_code WLMI.Dummy.colCode
stage_code WLMI.Dummy.trimCode
stage_code WLMI.Dummy.weightCode
stage_code WLMI.Dummy.multiple
stage_code WLMI.Dummy.extentCode
stage_code WLMI.Dummy.bonusCode
stage_code WLMI.Dummy.scaleCode
stage_fixed WLMI.Dummy.objectiveCode [t]
stage_code WLMI.Dummy.maskSource
stage_fixed WLMI.Dummy.prepareCode [t]
stage_code WLMI.LV.pre
stage_code WLMI.LV.combineCode
stage_code WLMI.LV.duo
stage_code WLMI.LV.shared
stage_code WLMI.Border.positiveCode
stage_code WLMI.Border.judge
stage_code WLMI.Flag.radixCode
stage_record WLMI.Skin.Lens
stage_code WLMI.MM.sliceCode
stage_code WLMI.MM.gatherCode
stage_code WLMI.MM.insideBatch
stage_code WLMI.MM.sandwich
stage_code WLMI.Gauss.turnCode
stage_code WLMI.Gauss.turn
stage_code WLMI.Gauss.tall
stage_code WLMI.Wood.sideCode
stage_code WLMI.Wood.mapCode
stage_code WLMI.Wood.edgesCode
stage_code WLMI.Wood.duoCode
stage_code WLMI.Wood.negCode
stage_code WLMI.Wood.stackCode
stage_code WLMI.Wood.pairCode
stage_code WLMI.Wood.scaleCode
stage_code WLMI.Wood.colsCode
stage_record WLMI.Skin.Kit
stage_code WLMI.Skin.guideCode
stage_code WLMI.Skin.lens
stage_code WLMI.Skin.kit
stage_code WLMI.Skin.setupCode
stage_code WLMI.Skin.planCode
stage_code WLMI.Skin.rebaseCode
stage_code WLMI.Skin.maskCode
stage_code WLMI.Skin.redCode
stage_code WLMI.Skin.clipCode
stage_code WLMI.Skin.focusCode
stage_code WLMI.Skin.blueCode
stage_code WLMI.Skin.reachCode
stage_code WLMI.Skin.linkCode
stage_code WLMI.Skin.maxCode
stage_code WLMI.Skin.seeCode
stage_code WLMI.Skin.shapeCode
stage_code WLMI.Skin.riseCode
stage_code WLMI.Skin.restrictCode
stage_code WLMI.Skin.narrowCode
stage_code WLMI.Skin.renewCode
stage_code WLMI.Skin.firstCode
stage_code WLMI.Skin.offerCode
stage_code WLMI.Skin.answerCode
stage_code WLMI.Skin.keepCode
stage_code WLMI.Skin.downUp
stage_code WLMI.Skin.Split.arrangeCode
stage_code WLMI.Skin.Split.onReplyCode
stage_code WLMI.Skin.Split.sortOut
stage_code WLMI.Skin.Split.onAskCode
stage_code WLMI.Skin.Split.sortIn
stage_code WLMI.Skin.Split.sorted
stage_code WLMI.Copanel.whichCode
stage_code WLMI.Copanel.sorting
end

section
/-! # Generating the three-port search and its initial data -/

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

stage_code WLMI.Copanel.restCode
stage_code WLMI.Copanel.placesCode
stage_code WLMI.Three.giveCode
stage_code WLMI.Three.blankCode
stage_code WLMI.Three.addOne
stage_code WLMI.Three.build
stage_code WLMI.Three.trio
stage_code WLMI.Three.parentCode
stage_code WLMI.Three.actCode
stage_code WLMI.Three.chooseCode
stage_code WLMI.Three.readCode
stage_code WLMI.Three.editCode
stage_code WLMI.Three.updateCode
stage_code WLMI.Three.doneCode
stage_code WLMI.Three.step
stage_code WLMI.Three.loadCode
stage_code WLMI.Three.search
stage_code WLMI.Scatter.stepCode
stage_code WLMI.Scatter.code
stage_code WLMI.Three.make
stage_code WLMI.Three.priceTable
stage_code WLMI.Portal.boardCode
stage_code WLMI.Portal.readoutCode
stage_code WLMI.Portal.netCode
stage_code WLMI.Three.seek
stage_code WLMI.Portal.solve
stage_code WLMI.Bisect.testCode
stage_code WLMI.Bisect.jumpCode
end
