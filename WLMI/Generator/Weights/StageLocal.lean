import WLMI.Generator.Weights.StageDense
import WLMI.Generator.Weights.StageOutliers
import WLMI.Recursion.LocalTheorem

/-! # The compact input in the dense part of the recursion -/

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

stage_code WLMI.Skin.Split.combine
stage_code WLMI.Skin.Split.borrow
stage_fixed WLMI.Skin.Local.digit_large [F,W,M,S]
stage_fixed WLMI.Skin.Local.digit_short [F,W,M,S]
stage_fixed WLMI.Skin.Local.child [F,W,M,S]
stage_fixed WLMI.Skin.Local.lift [F]
stage_fixed WLMI.Skin.Local.open_child [F,W,M,S]
