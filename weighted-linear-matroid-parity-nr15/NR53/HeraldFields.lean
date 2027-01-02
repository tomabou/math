import NR53.LaneState

/-! The only three scalar observations of the old controller used in a sparse scan. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look.ScanEnv
open Reserve
variable {F : Type} [Field F] [DecidableEq F]

structure ScanSame (u v : Reserve.Config F) : Prop where
  shape : u.2 = v.2
  wide : wideAt u.1 = wideAt v.1
  key : stageKey u = stageKey v
  rate : rateAt u.1 = rateAt v.1

theorem ScanSame.before {u v : Reserve.Config F} (p : ScanSame u v) :
    Reserve.oldAt u.1 = Reserve.oldAt v.1 := by
  funext j
  rw [Reserve.oldAt,Reserve.oldAt,p.rate]

end NR53.Front.Look.ScanEnv
