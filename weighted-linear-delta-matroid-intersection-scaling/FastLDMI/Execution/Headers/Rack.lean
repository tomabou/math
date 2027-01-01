import FastLDMI.Execution.Headers.Copy
import FastLDMI.Rack.Guide

/-! # The guide gets its extent from the array writer. -/

namespace FastLDMI.Rack

open LDMI Pulse Pulse.Consecutive

noncomputable section

variable {V : Type} [DecidableEq V]

def sizedBuild (v : Axis V) (J : Finset V) :=
  follow (observe (collect v J)) fun l => resume l fun a =>
    observe (do
      let _ ← ref a.size
      let g ← number v a.size a.view
      ref (Guide.mk a.size a.view g))

theorem sizedBuild_eq (v : Axis V) (J : Finset V) :
    sizedBuild v J = observe (build v J) := by
  simp only [sizedBuild,build,resume_eq,follow,observe,bind_val,bind_time]

end
end FastLDMI.Rack

