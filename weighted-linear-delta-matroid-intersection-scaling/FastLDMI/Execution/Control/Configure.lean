import FastLDMI.Execution.Control.CalibrateBound
import FastLDMI.Execution.Control.Locate

/-! Operational schedule selection for the ordinary tier. The target is clipped by a single scalar comparison before looking up a seed. -/

namespace FastLDMI.Steps.Arithmetic
open MM Blocking.Route.Pipe.Memo.Conveyor.Scalar Blocking.Tree
variable {A : Type} {n b a i j t u v k D N R L M Q r G d x p : ℕ}

open Control Format

def configRun (z : Kit) (p G : ℕ) : Calc Curve.Schedule :=
  let b := calibrate z.depth p
  let j := locate b.value 4 3 z.depth (min G (p+1))
  let x := Curve.Schedule.mk (Curve.atLevel z.pos j.value) b.value (z.menu j.value)
  ⟨x,[(.load,[z.depth]),(.load,[p]),(.load,[G])] ++ b.record ++
    [(.compare,[G,p+1,min G (p+1)])] ++ j.record ++ deliver 2 ++ deliver 3⟩

theorem config_agrees (z : Kit) (p G : ℕ) : (configRun z p G).Agrees (configure z p G) := by
  constructor
  · change _ = schedule z p G
    rw [configured]
    simp only [configRun,calibration_value,locate_value,Bank.repeated_eq]
    rfl
  simp only [configRun,List.length_append,List.length_cons,List.length_nil,deliver_cost,
    calibration_cost,locate_cost,calibration_value,configure,scale,nextBase,target,initBase,
    fields,fetch1,test1]
  omega

theorem config_within (z : Kit) (p G : ℕ) (h : G ≤ p+1) :
    Within (capacity z.depth p) (configRun z p G).record := by
  obtain ⟨u,v,k,w⟩ := scale_room z.pos p
  have l := z.pos
  simp only [configRun,within_join,calibration_value]
  refine ⟨⟨⟨⟨⟨?_,calibration_within z.pos p⟩,?_⟩,
    locate_within z.pos (by decide) (by decide) (scale_pos ..)
      (show 4*(3*z.depth) ≤ 12*z.depth by omega) k le_rfl (by omega) (by omega)⟩,
    deliver_bound _ _⟩,deliver_bound _ _⟩
  all_goals simp [Within];omega

end FastLDMI.Steps.Arithmetic
