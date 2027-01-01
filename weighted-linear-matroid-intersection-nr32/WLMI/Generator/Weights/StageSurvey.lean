import WLMI.Generator.Search.StageFar
import WLMI.Generator.Weights.StageDense
import WLMI.Trials.OuterCandidate

/-! # Generating the sampled projection and the scale tests -/

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

stage_code WLMI.Survey.takeCode
stage_code WLMI.Survey.oneCode
stage_record WLMI.Survey.Trial
stage_code WLMI.Survey.indexCode
stage_code WLMI.Survey.narrowCode
stage_code WLMI.Survey.spreadCode
stage_code WLMI.Survey.cleanCode
stage_code WLMI.Survey.restoreCode
stage_code WLMI.Survey.stepCode
stage_code WLMI.Far.binaryCode
stage_code WLMI.Far.nameCode
stage_code WLMI.Recover.plainCode
stage_code WLMI.Recover.crossCode
stage_code WLMI.Recover.originCode
stage_code WLMI.Recover.primeCode
stage_code WLMI.Recover.build
stage_code WLMI.Recover.fetchCode
stage_code WLMI.Recover.distances
stage_code WLMI.Recover.fieldsCode
stage_code WLMI.Recover.factorsCode
stage_code WLMI.Survey.flagsCode
stage_code WLMI.Survey.swapCode
stage_code WLMI.Survey.visibleCode
stage_code WLMI.Survey.markerCode
stage_code WLMI.Survey.polishCode
