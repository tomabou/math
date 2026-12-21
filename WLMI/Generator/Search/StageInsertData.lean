import WLMI.Generator.Search.StageTower
import WLMI.Uniformity.TwinRapid

/-! # Generating installation and rebuilding of priority trees -/

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

stage_record WLMI.Conga.Inserter
stage_code WLMI.Conga.passCode
stage_code WLMI.Conga.installCode
stage_code WLMI.Conga.stop
stage_code WLMI.Conga.grow
