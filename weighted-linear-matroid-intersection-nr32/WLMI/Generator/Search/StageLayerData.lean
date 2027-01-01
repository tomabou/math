import WLMI.Generator.Search.StageSum
import WLMI.Uniformity.TwinModerate

/-! # Generating normalization and a depth-first search pass -/

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

stage_code WLMI.Normalize.minorCode
stage_code WLMI.Normalize.appendCode
stage_code WLMI.Normalize.trimCode
stage_code WLMI.Normalize.mergeCode
stage_code WLMI.Normalize.collectCode
stage_code WLMI.Normalize.negateCode
stage_code WLMI.Normalize.selectCode
stage_code WLMI.Normalize.transformCode
stage_code WLMI.Normalize.normalCode
stage_code WLMI.Fast.dressCode
stage_code WLMI.Fast.refreshCode
stage_code WLMI.Fast.wide
stage_code WLMI.LV.prepare
stage_code WLMI.LV.step
stage_code WLMI.LV.batch
stage_code WLMI.LV.retry
stage_code WLMI.LV.cutoff
stage_record WLMI.Normalize.Builder
stage_code WLMI.Model.Build.natural
stage_code WLMI.Model.Build.push
stage_code WLMI.Model.Build.natLE
stage_code WLMI.Model.Build.realEq
stage_code WLMI.Model.Meter.unwind
stage_code WLMI.Model.Build.uncons
stage_code WLMI.Model.Build.headCode
stage_code WLMI.Layer.preferCode
stage_code WLMI.Layer.firstCode
stage_code WLMI.Layer.both
stage_code WLMI.Layer.deny
stage_code WLMI.Layer.resumeCode
stage_code WLMI.Layer.prevTest
stage_code WLMI.Layer.newCode
stage_code WLMI.Layer.sumNat
stage_code WLMI.Layer.precedingCode
stage_code WLMI.Layer.offsetCode
stage_code WLMI.Layer.columnCode
stage_code WLMI.Layer.rowCode
stage_code WLMI.Layer.resetCode
stage_code WLMI.Layer.compCode
stage_code WLMI.Layer.defectTest
stage_code WLMI.Layer.blankCode
stage_code WLMI.Layer.originCode
stage_code WLMI.Layer.remainderCode
stage_code WLMI.Layer.doubleCode
stage_code WLMI.Layer.beginCode
stage_code WLMI.Layer.weightsCode
stage_code WLMI.Layer.raisedCode
stage_code WLMI.Layer.seedCode
