import WLMI.Uniformity.TwinRapid
import WLMI.Uniformity.Coherent
import WLMI.Weights.Policy

/-! # Field independence of price refinement and the real-weight recursion -/

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

mirror_code WLMI.Flag.lifeCode
mirror_code WLMI.Flag.residualCode
mirror_code WLMI.Flag.endpointsCode
mirror_record WLMI.Flag.Fitter
mirror_code WLMI.Flag.vertexCode
mirror_code WLMI.Flag.paintBack
mirror_using WLMI.Flag.compileFit [g]
mirror_code WLMI.Flag.fitter
mirror_code WLMI.Flag.lowerCode
mirror_code WLMI.Flag.askFitCode
mirror_code WLMI.Flag.nextCode
mirror_using WLMI.Flag.useFitCode [go]
mirror_using WLMI.Flag.withFitCode [go]
mirror_code WLMI.Flag.lastCode
mirror_code WLMI.Flag.planCode
mirror_code WLMI.Flag.digits
