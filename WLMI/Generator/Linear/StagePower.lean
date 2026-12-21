import WLMI.Generator.Linear.StageExpression

/-! # Generating the powered product and its costed arrays -/

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

stage_code WLMI.Model.Meter.tabulate
stage_code WLMI.Model.Meter.traverse
stage_code WLMI.Model.Meter.cap
stage_code WLMI.Design.Power.makeCode
stage_code WLMI.Design.Power.rowsCode
stage_code WLMI.Design.Power.subC
stage_code WLMI.Design.Power.mulC
stage_code WLMI.Design.Power.divC
stage_code WLMI.Design.Power.modC
stage_code WLMI.Design.Power.lessC
stage_code WLMI.Design.Power.finC
stage_code WLMI.Design.Power.addrC
stage_code WLMI.Design.Power.countIn
stage_code WLMI.Design.Power.repeatC
stage_code WLMI.Design.Power.powCode
stage_code WLMI.Design.Power.powC
stage_code WLMI.Design.Power.partCode
stage_code WLMI.Design.Power.partC
stage_code WLMI.Design.Power.dotStep
stage_code WLMI.Design.Power.dotCode
stage_code WLMI.Design.Power.tasksMeter
stage_code WLMI.Design.Power.tasksCode
stage_code WLMI.Design.Power.sumC
stage_code WLMI.Design.Power.digitC
stage_code WLMI.Design.Power.withinCode
stage_code WLMI.Design.Power.dispatchCode
stage_code WLMI.Design.Power.sendCode
stage_code WLMI.Design.Power.xCode
stage_code WLMI.Design.Power.yCode
stage_code WLMI.Design.Power.addressCode
stage_code WLMI.Design.Power.chainStep
stage_code WLMI.Design.Power.chainCode
stage_code WLMI.Design.Power.stepCode
stage_code WLMI.Design.Power.amplifyCode
stage_code WLMI.Design.Power.turnCode
stage_code WLMI.Design.Power.bookCode
stage_code WLMI.Design.Power.denseCode
stage_code WLMI.Design.Power.enclosedCode
stage_code WLMI.Design.Power.exposedCode
stage_code WLMI.Design.Power.unitCode
stage_code WLMI.Design.Power.columnsCode
stage_code WLMI.Design.Power.togetherCode
stage_code WLMI.Design.Power.readTabCode
stage_code WLMI.Design.Power.loadCode
stage_code WLMI.Design.Power.placeCode
stage_code WLMI.Design.Power.undoCode
stage_code WLMI.Design.Power.placeB
stage_code WLMI.Design.Power.amplifyB
stage_code WLMI.Design.Power.denseB
stage_code WLMI.Design.Power.turnB
stage_code WLMI.Design.Power.bookB
stage_code WLMI.Design.Power.undoB
stage_code WLMI.Design.Power.togetherB
stage_code WLMI.Design.Power.exposedB
stage_code WLMI.Design.Power.leftCode
stage_code WLMI.Design.Power.rightCode
stage_code WLMI.Design.Power.arrangeCode
stage_code WLMI.Design.Power.leftProgram
stage_code WLMI.Design.Power.rightProgram
