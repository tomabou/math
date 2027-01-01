import WLMI.Generator.Basic.StageCommand
import WLMI.Uniformity.TwinBase

section
/-! # Generating scalar programs, fixed loops and bounded commands -/

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

stage_code WLMI.Model.Build.branch
stage_code WLMI.Model.Build.bounded
stage_code WLMI.Model.Build.limit
stage_code WLMI.Model.Build.seq
stage_code WLMI.Model.Build.pair
stage_code WLMI.Model.Build.atom
stage_code WLMI.Model.Build.share
stage_code WLMI.Model.Build.equal
stage_code WLMI.Model.Build.cond
stage_code WLMI.Model.Build.casesS
stage_code WLMI.Model.Build.casesO
stage_code WLMI.Model.Build.table
stage_code WLMI.Model.Build.fold
stage_code WLMI.Model.Build.ntag
stage_code WLMI.Model.Build.isLabel
stage_code WLMI.Model.Build.some
stage_code WLMI.Model.Build.proj₁
stage_code WLMI.Model.Build.left
stage_code WLMI.Model.Build.mapO
stage_code WLMI.Model.Build.kmul
stage_code WLMI.Model.Build.kdiv
stage_code WLMI.Model.Build.join
stage_code WLMI.Model.Build.isZero
stage_code WLMI.Model.Build.radd
stage_code WLMI.Model.Build.realPart
stage_code WLMI.Model.Build.proj₂
stage_code WLMI.Model.Build.intPart
stage_code WLMI.Model.Build.plusKey
stage_code WLMI.Model.Build.keyPlus
stage_code WLMI.Model.Build.nadd
stage_code WLMI.Model.Build.kadd
stage_code WLMI.Model.Build.rsub
stage_code WLMI.Model.Build.subKey
stage_code WLMI.Model.Build.keySub
stage_code WLMI.Model.Build.ksub
stage_code WLMI.Model.Build.bidding
stage_code WLMI.Model.Build.keyTest
stage_code WLMI.Model.Build.nEq
stage_code WLMI.Model.Build.read
stage_code WLMI.Model.Build.empty
stage_code WLMI.Model.Build.rle
stage_code WLMI.Model.Build.key0
stage_code WLMI.Model.Build.getD
stage_code WLMI.Model.Build.keyCmp
stage_code WLMI.Model.Build.right
stage_code WLMI.Model.Build.pricing
end

section
/-! # Generating the deterministic solver and its two row scans -/

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

stage_code WLMI.Model.Build.bestOfTwo
stage_code WLMI.Model.Build.replicate
stage_code WLMI.Model.Build.changeCell
stage_code WLMI.Model.Build.pivotEntry
stage_code WLMI.Model.Build.pivotCode
stage_code WLMI.Model.Build.scanCode
stage_code WLMI.LV.bits
stage_code WLMI.LV.chain
stage_code WLMI.LV.pureCmd
stage_code WLMI.LV.Jet.applyB
stage_code WLMI.LV.Jet.branch
stage_code WLMI.LV.Jet.plain
stage_code WLMI.LV.Jet.input
stage_code WLMI.LV.Jet.link
stage_code WLMI.LV.Jet.carry
stage_code WLMI.Model.Meter.casesO
stage_code WLMI.Model.Meter.seq
stage_code WLMI.Model.Meter.pair
stage_code WLMI.Model.Meter.equal
stage_code WLMI.Model.Meter.branch
stage_code WLMI.Model.Build.meter
stage_code WLMI.Model.Meter.weaken
stage_code WLMI.Model.Build.offerACode
stage_code WLMI.Model.Build.colCode
stage_code WLMI.Model.Build.offerBCode
stage_code WLMI.Model.Build.rowCode
stage_code WLMI.Model.Build.cheapestCode
stage_code WLMI.Model.Build.locator
stage_code WLMI.Damp.relaxCode
stage_code WLMI.Damp.stepCode
stage_code WLMI.Damp.limitCode
stage_code WLMI.Model.Build.initCode
stage_code WLMI.Model.Build.replace
stage_code WLMI.Model.Build.liftCode
stage_code WLMI.Model.Build.exitCode
stage_code WLMI.Model.Build.locateCode
stage_code WLMI.Model.Build.growCode
stage_code WLMI.Model.Build.continueCode
stage_code WLMI.Model.Build.tickHitCode
stage_code WLMI.Model.Build.tickCode
stage_code WLMI.Model.Build.searchCode
stage_code WLMI.Model.Build.pivotAt
stage_code WLMI.Model.Build.insertCode
stage_code WLMI.Model.Build.slideCode
stage_code WLMI.Model.Build.keepCode
stage_code WLMI.Model.Build.moveHitCode
stage_code WLMI.Model.Build.moveCode
stage_code WLMI.Model.Build.walkCode
stage_code WLMI.Model.Build.augCode
stage_code WLMI.Model.Build.totalCode
stage_code WLMI.Model.Build.countCode
stage_code WLMI.Model.Build.finishCode
stage_code WLMI.Model.Build.peakCode
stage_code WLMI.Model.Build.vacantCode
stage_code WLMI.Model.Build.startCode
stage_code WLMI.Model.Build.improveCode
stage_code WLMI.Model.Build.roundCode
stage_code WLMI.Model.Build.fallback
stage_code WLMI.deterministic
stage_code WLMI.Cert.cutCode
stage_code WLMI.Cert.advanceCode
stage_code WLMI.Cert.findCode
stage_code WLMI.Cert.moveToCode
stage_code WLMI.Cert.nextCode
stage_code WLMI.Cert.saveCode
stage_code WLMI.Cert.stepCode
stage_code WLMI.Cert.generateCode
stage_code WLMI.Reduce.everyCode
stage_code WLMI.Reduce.both
stage_code WLMI.Reduce.leastCode
stage_code WLMI.Reduce.checkCode
stage_code WLMI.Reduce.checkAt
stage_code WLMI.Reduce.verifyCode
stage_code WLMI.Reduce.verdictCode
stage_code WLMI.Reduce.rowsCode
stage_code WLMI.Reduce.sepCode
stage_code WLMI.Reduce.nameCode
stage_code WLMI.Reduce.lookup
stage_code WLMI.Reduce.labelCode
stage_code WLMI.Reduce.frontCode
stage_code WLMI.Reduce.backCode
stage_code WLMI.Reduce.rightCode
stage_code WLMI.Reduce.sideCode
stage_code WLMI.Reduce.leftCode
stage_code WLMI.Reduce.restrictCode
end
