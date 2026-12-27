import WLMI.Recursion.LocalTime
import WLMI.Blocking.PanelSpace
import WLMI.Recursion.SurveyTools
import WLMI.Blocking.Menu

section
/-! # Field independence of the projected recursive calls -/

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

mirror_code WLMI.Skin.Local.product
mirror_code WLMI.Skin.Local.nearSelect
mirror_code WLMI.Skin.Local.regular
mirror_code WLMI.Skin.Local.equipment
mirror_code WLMI.Skin.Local.nearKit
mirror_code WLMI.Skin.Local.tick
end

section
/-! # Field independence of the priority order and the frozen search pipeline -/

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

mirror_code WLMI.Far.cmp
mirror_code WLMI.Far.orderCode
mirror_code WLMI.Far.turnCode
mirror_code WLMI.Far.prevCode
mirror_code WLMI.Far.uptoCode
mirror_code WLMI.Far.lexCode
mirror_code WLMI.Far.readCode
mirror_code WLMI.Far.bookCode
mirror_code WLMI.Far.combine
mirror_code WLMI.Far.lessCode
mirror_code WLMI.Far.gapCode
mirror_code WLMI.Far.gateCode
mirror_code WLMI.Far.highestCode
mirror_code WLMI.Far.arrangeCode
mirror_code WLMI.Far.stopCode
mirror_code WLMI.Far.groupCode
mirror_code WLMI.Far.noteCode
mirror_code WLMI.Far.placeCode
mirror_code WLMI.Far.siteOfCode
mirror_code WLMI.Far.outputCode
mirror_code WLMI.Far.giveCode
mirror_code WLMI.Far.factorACode
mirror_code WLMI.Far.factorBCode
mirror_code WLMI.Far.piecesCode
mirror_code WLMI.Far.openCode
mirror_code WLMI.Far.initialCode
mirror_record WLMI.Flow.Reader
mirror_code WLMI.Flow.Reader.add
mirror_code WLMI.Flow.Reader.cap
mirror_code WLMI.Flow.exactMeter
mirror_record WLMI.Flow.Site
mirror_record WLMI.Flow.Port
mirror_code WLMI.Flow.Aux.out
mirror_code WLMI.Flow.Aux.here
mirror_code WLMI.Flow.Leaf.popCode
mirror_code WLMI.Flow.Leaf.feedCode
mirror_code WLMI.Flow.Leaf.ownCode
mirror_code WLMI.Flow.Leaf.acceptCode
mirror_code WLMI.Flow.Leaf.startCode
mirror_code WLMI.Flow.Leaf.readerCode
mirror_code WLMI.Flow.Leaf.reader
mirror_code WLMI.Flow.Gate.muteCode
mirror_code WLMI.Flow.Gate.nextCode
mirror_code WLMI.Flow.Gate.readerCode
mirror_code WLMI.Flow.Gate.reader
mirror_code WLMI.Flow.Emit.sendCode
mirror_code WLMI.Flow.Emit.stepCode
mirror_code WLMI.Flow.Emit.fetchCode
mirror_code WLMI.Flow.Emit.reader
mirror_code WLMI.Flow.Batch.incCode
mirror_code WLMI.Flow.Batch.issuedCode
mirror_code WLMI.Flow.Batch.updateCode
mirror_code WLMI.Flow.Batch.bodyCode
mirror_code WLMI.Flow.Batch.fetchCode
mirror_code WLMI.Flow.Batch.scanCode
mirror_code WLMI.Flow.Batch.startCode
mirror_code WLMI.Flow.Batch.gather
mirror_code WLMI.Flow.Batch.arrayCode
mirror_code WLMI.Flow.Batch.attachCode
mirror_code WLMI.Flow.Batch.spreadCode
mirror_code WLMI.Flow.Batch.listCode
mirror_record WLMI.Flow.Batch.Press
mirror_code WLMI.Flow.Batch.collectCode
mirror_code WLMI.Flow.Batch.bakeCode
mirror_code WLMI.Flow.Batch.fryCode
mirror_code WLMI.Flow.Batch.unloadCode
mirror_code WLMI.Flow.Batch.stepCode
mirror_code WLMI.Flow.Batch.reader
mirror_record WLMI.Flow.Line
mirror_code WLMI.Flow.bridge
mirror_code WLMI.Flow.single
mirror_code WLMI.Flow.line
mirror_code WLMI.Flow.Top.startCode
mirror_code WLMI.Flow.Top.collectCode
mirror_code WLMI.Flow.Top.consumeCode
mirror_code WLMI.Flow.Top.drain
mirror_code WLMI.Flow.Top.endCode
mirror_code WLMI.Flow.Top.consume
mirror_code WLMI.Flow.Top.priming
mirror_code WLMI.Chase.setCode
mirror_code WLMI.Chase.Live.topCode
mirror_code WLMI.Chase.Live.decodeCode
mirror_code WLMI.Chase.Live.encodeCode
mirror_code WLMI.Chase.Live.rtCode
mirror_code WLMI.Chase.Live.lbCode
mirror_code WLMI.Chase.Live.updateCode
mirror_code WLMI.Chase.Live.foldCode
mirror_code WLMI.Chase.Live.prepCode
mirror_code WLMI.Chase.Live.replayCode
mirror_code WLMI.Chase.collect
mirror_code WLMI.Chase.rowsCode
mirror_code WLMI.Chase.sourceCode
mirror_code WLMI.Chase.finalCode
mirror_code WLMI.Chase.usableCode
mirror_code WLMI.Chase.toBoardCode
mirror_code WLMI.Chase.sinkCode
mirror_record WLMI.Chase.Handler
mirror_code WLMI.Chase.Handler.site
mirror_code WLMI.Chase.Handler.stateCode
mirror_code WLMI.Chase.Handler.firstNode
set_option twin.expand "WLMI.Flow.Top.pipeline" in
mirror_code WLMI.Chase.Handler.pipelineCmd
mirror_code WLMI.Chase.Handler.beginCode
mirror_code WLMI.Chase.Handler.traceMeter
mirror_code WLMI.Chase.Handler.code
mirror_code WLMI.Panel.unitCode
mirror_code WLMI.Panel.dot
mirror_code WLMI.Panel.dotsCode
mirror_code WLMI.Panel.dotsC
mirror_code WLMI.Panel.markCode
mirror_code WLMI.Panel.leftCode
mirror_code WLMI.Panel.UC
mirror_code WLMI.Panel.sparseCode
mirror_code WLMI.Panel.rightCode
mirror_code WLMI.Panel.negCode
mirror_code WLMI.Panel.mixCode
mirror_code WLMI.Panel.minusCode
mirror_code WLMI.Panel.plusC
mirror_code WLMI.Panel.mixC
mirror_code WLMI.Panel.divCode
mirror_code WLMI.Panel.VC
mirror_code WLMI.Panel.minusC
mirror_code WLMI.Panel.valueCode
mirror_code WLMI.Panel.columnCode
mirror_code WLMI.Panel.emptyCode
mirror_code WLMI.Panel.rowCode
mirror_code WLMI.Panel.pushCode
mirror_code WLMI.Panel.embedCode
mirror_code WLMI.Panel.extendCode
end

section
/-! # Field independence of the sampled projection and the scale tests -/

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

mirror_code WLMI.Survey.takeCode
mirror_code WLMI.Survey.oneCode
mirror_record WLMI.Survey.Trial
mirror_code WLMI.Survey.indexCode
mirror_code WLMI.Survey.narrowCode
mirror_code WLMI.Survey.spreadCode
mirror_code WLMI.Survey.cleanCode
mirror_code WLMI.Survey.restoreCode
mirror_code WLMI.Survey.trial
mirror_using WLMI.Survey.stepCode [f,go]
mirror_code WLMI.Survey.compiled
mirror_code WLMI.Far.binaryCode
mirror_code WLMI.Far.nameCode
mirror_code WLMI.Recover.plainCode
mirror_code WLMI.Recover.crossCode
mirror_code WLMI.Recover.originCode
mirror_code WLMI.Recover.primeCode
mirror_code WLMI.Recover.build
mirror_code WLMI.Recover.fetchCode
mirror_code WLMI.Recover.distances
mirror_code WLMI.Recover.fieldsCode
mirror_code WLMI.Recover.factorsCode
mirror_code WLMI.Survey.flagsCode
mirror_code WLMI.Survey.swapCode
mirror_code WLMI.Survey.visibleCode
mirror_code WLMI.Survey.markerCode
mirror_code WLMI.Survey.polishCode
mirror_code WLMI.Survey.initialCode
mirror_code WLMI.Survey.panelCode
mirror_code WLMI.Survey.polishNewCode
mirror_code WLMI.Survey.plotCode
mirror_code WLMI.Recover.backCode
mirror_code WLMI.Recover.infoCode
mirror_code WLMI.Recover.sew
mirror_code WLMI.Survey.equipment

mirror_code WLMI.Far.look
end

section
/-! # Field independence of the panel search and the epoch transition -/

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

mirror_record WLMI.Panel.Press
mirror_code WLMI.Panel.removeCode
mirror_code WLMI.Panel.selectCode
mirror_code WLMI.Panel.combineCode
mirror_code WLMI.Panel.transCode
mirror_code WLMI.Panel.flushCode
mirror_code WLMI.Panel.clearCode
mirror_code WLMI.Panel.rollCode
mirror_code WLMI.Panel.tipCode
mirror_code WLMI.Panel.entryCode
mirror_code WLMI.Panel.putCode
mirror_code WLMI.Panel.reviseCode
mirror_code WLMI.Panel.corePop
mirror_code WLMI.Panel.popCode
mirror_code WLMI.Panel.permittedCode
mirror_code WLMI.Panel.checkedCode
mirror_code WLMI.Panel.undo
mirror_code WLMI.Ribbon.capC
mirror_code WLMI.Ribbon.prefCode
mirror_code WLMI.Ribbon.prefC
mirror_code WLMI.Ribbon.diffCode
mirror_code WLMI.Ribbon.blankCode
mirror_code WLMI.Ribbon.rangeCode
mirror_code WLMI.Bands.cmp
mirror_code WLMI.Bands.layoutCode
mirror_code WLMI.Bands.rawCode
mirror_code WLMI.Bands.takeCode
mirror_code WLMI.Bands.sliceCode
mirror_code WLMI.Bands.sliceC
mirror_code WLMI.Bands.shiftCode
mirror_code WLMI.Bands.queryCode
mirror_code WLMI.Bands.targetCode
mirror_record WLMI.Bands.Tile
mirror_code WLMI.Bands.inputsCode
mirror_code WLMI.Bands.firstCode
mirror_code WLMI.Bands.portionCode
mirror_code WLMI.Bands.projectedCode
mirror_code WLMI.Bands.partsCode
mirror_code WLMI.Bands.reduceCode
mirror_code WLMI.Bands.groupCode
mirror_code WLMI.Bands.boundCode
mirror_code WLMI.Bands.limitsCode
mirror_record WLMI.Bands.Rack
mirror_code WLMI.Bands.rack
mirror_code WLMI.Bands.numberCode
mirror_code WLMI.Bands.site
mirror_code WLMI.Bands.markCode
mirror_code WLMI.Bands.eraseCode
mirror_code WLMI.Bands.zapCode
mirror_code WLMI.Bands.light
mirror_code WLMI.Bands.lampCode
mirror_code WLMI.Bands.checkCode
mirror_code WLMI.Bands.readCode
mirror_code WLMI.Bands.lookCode
mirror_code WLMI.Bands.askCode
mirror_code WLMI.Bands.port
mirror_code WLMI.Bands.solo
mirror_code WLMI.Bands.passthrough
mirror_code WLMI.Bands.crossing
mirror_code WLMI.Bands.startNode
mirror_code WLMI.Bands.repackCode
mirror_code WLMI.Bands.device
mirror_code WLMI.Bands.assembleCode
mirror_code WLMI.Bands.handler
mirror_record WLMI.Epoch.Engine
mirror_code WLMI.Epoch.prepareCode
mirror_code WLMI.Epoch.seek
mirror_code WLMI.Epoch.goneCode
mirror_code WLMI.Epoch.shrinkCode
mirror_code WLMI.Epoch.dataCode
mirror_code WLMI.Epoch.reuseCode
mirror_code WLMI.Epoch.freshCode
mirror_code WLMI.Epoch.renewCode
mirror_code WLMI.Epoch.routeCode
mirror_code WLMI.Epoch.parametersCode
mirror_code WLMI.Epoch.continueCode
mirror_code WLMI.Epoch.followCode
mirror_code WLMI.Epoch.step
mirror_code WLMI.Epoch.firstCode
mirror_code WLMI.Epoch.startCode
mirror_code WLMI.Epoch.savePhaseCode
mirror_code WLMI.Epoch.closeCode
mirror_code WLMI.Epoch.rep
mirror_code WLMI.Epoch.readBack
mirror_code WLMI.Epoch.run
mirror_code WLMI.Epoch.phase
end
