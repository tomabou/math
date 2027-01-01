import WLMI.Generator.Weights.StageQuantile
import WLMI.Generator.Search.StageRapid
import WLMI.Uniformity.TwinFlag

/-! # Generating the live endpoints and their residuals -/

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

stage_code WLMI.Flag.lifeCode
stage_code WLMI.Flag.residualCode
stage_code WLMI.Flag.endpointsCode
stage_record WLMI.Flag.Fitter
stage_code WLMI.Flag.vertexCode
stage_code WLMI.Flag.paintBack
stage_code WLMI.Flag.compileFit
stage_code WLMI.Flag.lowerCode
stage_code WLMI.Flag.askFitCode
stage_code WLMI.Flag.nextCode
stage_code WLMI.Flag.useFitCode
stage_code WLMI.Flag.withFitCode
stage_code WLMI.Flag.lastCode
stage_brief WLMI.Flag.Policy
stage_fixed WLMI.Flag.digits [M,S]
