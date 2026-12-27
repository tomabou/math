import WLMI.Extension.GuideGates
import WLMI.Extension.Plug

/-! # Field independence of alphabet construction and simulated arithmetic -/

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

mirror_code WLMI.Scalar.basisCode
mirror_code WLMI.Uniform.packCode
mirror_code WLMI.Uniform.nudgeCode
mirror_code WLMI.Uniform.mixCode
mirror_code WLMI.Uniform.randomCode
mirror_code WLMI.Uniform.unitCode
mirror_code WLMI.Uniform.injectCode
