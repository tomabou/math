import WLMI.Generator.Search.StageOrdering
import WLMI.Generator.Search.StageSketch
import WLMI.Generator.Basic.StageMany

/-! # Generating the priority order, masks and search data -/

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

stage_code WLMI.Ordering.indices
stage_code WLMI.Ordering.sortCode
stage_code WLMI.Ordering.arrangeCode
stage_code WLMI.Sketch.pickCode
stage_code WLMI.Sketch.eraseCode
stage_code WLMI.Sketch.castCode
stage_code WLMI.Sketch.loadCode
stage_code WLMI.Delay.putCol
stage_code WLMI.Delay.entryL
stage_code WLMI.Delay.dotCode
stage_code WLMI.Delay.rightVec
stage_code WLMI.Delay.putRow
stage_code WLMI.Delay.entryR
stage_code WLMI.Delay.getRow
stage_code WLMI.Delay.leftVec
stage_code WLMI.Delay.vplus
stage_code WLMI.Delay.getCol
stage_code WLMI.Near.cmp
stage_record WLMI.Near.Oracle
stage_code WLMI.Near.plane
stage_code WLMI.Near.vectorCode
stage_code WLMI.Near.storeCode
stage_code WLMI.Near.oracle
stage_record WLMI.Conga.Device
stage_code WLMI.Conga.device
stage_code WLMI.Conga.blank
stage_code WLMI.Conga.dispCode
stage_code WLMI.Conga.setCode
stage_code WLMI.Conga.registerCode
stage_code WLMI.Conga.putCellCode
stage_code WLMI.Conga.bindO
stage_code WLMI.Conga.atCode
stage_code WLMI.Conga.prefCode
stage_code WLMI.Conga.takeBlueCode
stage_code WLMI.Conga.takeRedCode
stage_code WLMI.Conga.constructCode
stage_code WLMI.Conga.sitesCode
stage_code WLMI.Conga.loadRed
stage_code WLMI.Conga.makeCode
stage_code WLMI.Conga.cleanCode
stage_code WLMI.Conga.topCode
stage_code WLMI.Conga.appendCode
stage_code WLMI.Conga.recoveryCode
