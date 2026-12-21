import WLMI.Generator.Search.StageInsert

section
/-! # Generating the delayed dictionary and both search representations -/

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

stage_code WLMI.Half.concatenate
stage_code WLMI.Half.combine
stage_code WLMI.Half.zeros
stage_code WLMI.Half.colCode
stage_code WLMI.Half.colBuild
stage_code WLMI.Half.rowCode
stage_code WLMI.Half.rowBuild
stage_code WLMI.Half.blueCode
stage_code WLMI.Half.resumeCode
stage_code WLMI.Half.giveCode
stage_code WLMI.Half.targetCode
stage_code WLMI.Half.thenCode
stage_code WLMI.Half.chooseCode
stage_code WLMI.Half.decisionCode
stage_code WLMI.Half.addOne
stage_code WLMI.Half.blankCode
stage_code WLMI.Half.build
stage_code WLMI.Half.readStep
stage_code WLMI.Half.step
stage_code WLMI.Half.prepareCode
stage_code WLMI.Half.search
stage_code WLMI.Delay.rightSlice
stage_code WLMI.Delay.rightQuery
stage_code WLMI.Delay.leftSlice
stage_code WLMI.Delay.leftTable
stage_code WLMI.Delay.leftQuery
stage_code WLMI.Delay.rightTable
stage_code WLMI.Delay.inspect
stage_code WLMI.Delay.betaCode
stage_code WLMI.Delay.alphaCode
stage_code WLMI.Delay.coeffCode
stage_code WLMI.Delay.enlargeCode
stage_code WLMI.Delay.diagCode
stage_code WLMI.Delay.amendCode
stage_code WLMI.Delay.writeCode
stage_code WLMI.Delay.pushCode
stage_code WLMI.Delay.patchCode
stage_code WLMI.Delay.checkpointCode
stage_code WLMI.Delay.freshCode
stage_code WLMI.Delay.flushCode
stage_code WLMI.Delay.advanceCode
stage_code WLMI.Delay.startCode
stage_code WLMI.Delay.lastCode
stage_code WLMI.Delay.resetCode
stage_code WLMI.Delay.secondTest
stage_code WLMI.Delay.perform
stage_code WLMI.Delay.rebuildCode
stage_code WLMI.Delay.firstTest
stage_code WLMI.Delay.reviseCode
stage_code WLMI.Delay.retainCode
stage_code WLMI.Delay.bumpCode
stage_code WLMI.Delay.nextCode
stage_code WLMI.MM.tile
stage_code WLMI.MM.strip
stage_fixed WLMI.MM.Family.ofScale [a,b,c,s,F]
stage_fixed WLMI.MM.smallRight [F]
stage_fixed WLMI.MM.smallLeft [F]
stage_fixed WLMI.MM.smallMiddle [F]
stage_fixed WLMI.MM.fullRight [F]
stage_fixed WLMI.Delay.updateCode [F]
stage_code WLMI.Delay.slotRowCode
stage_code WLMI.Delay.slotColCode
stage_code WLMI.Delay.colTest
stage_code WLMI.Delay.vzero
stage_code WLMI.Delay.rowTest
stage_code WLMI.Delay.rows
stage_code WLMI.Delay.rowCode
stage_code WLMI.Delay.columns
stage_code WLMI.Layer.byRank
stage_record WLMI.Sparse.Kit
stage_code WLMI.Sparse.kit
stage_code WLMI.Sparse.via
stage_code WLMI.Sparse.leftCode
stage_code WLMI.Sparse.rightCode
stage_code WLMI.Sparse.colCode
stage_code WLMI.Sparse.rowCode
stage_code WLMI.Sparse.allCode
stage_code WLMI.Sparse.mateCode
stage_code WLMI.Sparse.dropCode
stage_code WLMI.Sparse.rowErase
stage_code WLMI.Sparse.removeICode
stage_code WLMI.Sparse.removeECode
stage_code WLMI.Sparse.namesCode
stage_code WLMI.Sparse.refreshCode
stage_code WLMI.Sparse.infoCode
stage_code WLMI.Sparse.rebuildCode
stage_code WLMI.Sparse.forgetCode
stage_code WLMI.Sparse.repairCode
stage_fixed WLMI.Sparse.baseCode [M]
stage_fixed WLMI.Sparse.commitCode [M]
stage_code WLMI.Sparse.moveCode
stage_fixed WLMI.Sparse.popCode [M]
stage_fixed WLMI.Sparse.undoCode [M]
stage_code WLMI.Sparse.startCode
stage_code WLMI.Sparse.hitCode
stage_code WLMI.Sparse.tryCode
stage_code WLMI.Sparse.nodeCode
stage_code WLMI.Sparse.decideCode
stage_code WLMI.Sparse.skipCode
stage_code WLMI.Sparse.saved
stage_code WLMI.Sparse.missCode
stage_code WLMI.Sparse.extract
stage_code WLMI.Sparse.gotoCode
stage_fixed WLMI.Sparse.dispatch [M]
stage_code WLMI.Sparse.askCode
stage_fixed WLMI.Sparse.stepCode [M]
stage_code WLMI.Sparse.orderCode
stage_code WLMI.Sparse.unpackCode
stage_code WLMI.Sparse.packCode
stage_code WLMI.Sparse.initCode
stage_fixed WLMI.Sparse.roundCode [M]
stage_fixed WLMI.Sparse.phase [M]
stage_code WLMI.Half.factorCode
stage_code WLMI.Half.factorsCode
stage_code WLMI.Half.minCode
stage_code WLMI.Half.renewCode
stage_code WLMI.LV.sliceCode
stage_code WLMI.Rapid.setupCode
stage_record WLMI.Rapid.Kit
end

section
/-! # Generating the two delayed updates and the data of a blocking phase -/

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

stage_fixed WLMI.Rapid.kit [M]
stage_fixed WLMI.Rapid.rebuildCode [M]
stage_fixed WLMI.Rapid.patchCode [M]
stage_fixed WLMI.Rapid.beginCode [M]
stage_fixed WLMI.Rapid.branchCode [M]
stage_fixed WLMI.Rapid.closeCode [M]
stage_fixed WLMI.Rapid.testCode [M]
stage_fixed WLMI.Rapid.cycleRun [M]
stage_fixed WLMI.Rapid.step [M]
stage_fixed WLMI.Rapid.wrapper [M]
stage_fixed WLMI.Rapid.loopCode [M]
stage_fixed WLMI.Rapid.oneStart [M]
stage_fixed WLMI.Rapid.oneUnload [M]
stage_fixed WLMI.Rapid.unload [M]
stage_fixed WLMI.Rapid.load [M]
stage_fixed WLMI.Rapid.convert [M]
stage_fixed WLMI.Rapid.refineCode [M]
stage_fixed WLMI.Rapid.toRaw [M]
stage_fixed WLMI.Rapid.digitCmd [M]
stage_fixed WLMI.Rapid.applyDigit [M]
stage_fixed WLMI.Rapid.initial [M]
stage_fixed WLMI.Rapid.extra [M]
end

section
/-! # Constructing the graph of incident endpoints and its auxiliary lengths -/

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

stage_code WLMI.Ball.incidentCode
stage_code WLMI.Ball.enumerateCode
stage_code WLMI.Ball.present
stage_code WLMI.Ball.amountCode
stage_code WLMI.Ball.sideCode
stage_code WLMI.Ball.queryCode
stage_code WLMI.Ball.lookCode
stage_code WLMI.Ball.changeCode
stage_code WLMI.Ball.restCode
stage_code WLMI.Ball.attachCode
stage_code WLMI.Ball.decideCode
stage_code WLMI.Ball.growCode
stage_code WLMI.Ball.checkCode
stage_code WLMI.Ball.enterCode
stage_code WLMI.Ball.freshStepCode
stage_code WLMI.Ball.actionCode
stage_code WLMI.Ball.emptyBook
stage_record WLMI.Ball.Engine
stage_code WLMI.Ball.startCode
stage_code WLMI.Ball.initCode
stage_code WLMI.Ball.partitionCode
stage_code WLMI.Ball.engine
stage_code WLMI.Ball.blinkCode
stage_code WLMI.Ball.weightCode
stage_code WLMI.Ball.markCode
stage_code WLMI.Ball.seenCode
stage_code WLMI.Ball.indexCost
stage_code WLMI.Ball.useLabel
stage_code WLMI.Ball.fireCode
stage_code WLMI.Ball.coordCode
stage_code WLMI.Ball.loadCode
stage_code WLMI.Ball.radiusCode
stage_code WLMI.Ball.scoreCode
stage_code WLMI.Ball.biggestCode
stage_code WLMI.Ball.selectCode
stage_code WLMI.Ball.rateCode
stage_code WLMI.Ball.outcomeCode
stage_code WLMI.Ball.supplyCode
stage_code WLMI.Ball.sampleCode
stage_record WLMI.Ball.Device
stage_code WLMI.Ball.firstCode
stage_code WLMI.Ball.moreCode
end
