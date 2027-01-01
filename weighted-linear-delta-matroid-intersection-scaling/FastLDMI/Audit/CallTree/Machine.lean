import FastLDMI.Audit.CallTree.PlanUnique
import FastLDMI.Global.Dispatch
import FastLDMI.Global.Cost

/-! # Compiling all branches of the physical machine -/

namespace FastLDMI.CallTree
open Global Numeric Numeric.Machine Numeric.Dispatch Tier
noncomputable section
set_option maxHeartbeats 250000
set_option synthInstance.maxSize 2300
set_option maxRecDepth 3600

variable {K I : Type} [Field K] [DecidableEq K] [Fintype I] [DecidableEq I] {t m : ℕ}
  {p : Global.Machine t m I K} {v : Vouchers} {k : Global.Prices}


/-- Every invocation is exhibited, including the two numerical programs
of zone selection and the conditional upper rebuild on reset. -/
def commandPlan (p : Global.Machine t m I K) (b : HeapTree t m)
    (x : Runtime (Fin t) I K (Fin m)) (q : Request (Fin t) (Fin m)) :
    Plan (Global.command p b x q) :=
  match q with
  | .reset =>
    .chain (.chain (.number _ _) fun _ => .number _ _) fun _ =>
      .chain (.calc _) fun _ =>
        .branch _
          (.chain (.calc _) fun _ =>
            .chain (.calc _) fun _ =>
              .chain (.invoke _ _) fun _ => .calc _)
          (.calc _)
  | .watch => .decode _ fun _ => .chain (.invoke _ _) fun _ => .calc _
  | .batch => .decode _ fun _ => .chain (.invoke _ _) fun _ => .calc _
  | .maximum => .chain (.calc _) fun _ => .calc _
  | .consume _ => .chain (.calc _) fun _ => .calc _
  | .prepare _ => .chain (.invoke _ _) fun _ => .calc _
  | .release => .decode _ fun _ => .branch _ (.calc _) (.chain (.calc _) fun _ => .calc _)
  | .sizes => .chain (.invoke _ _) fun _ => .calc _
  | .width _ _ _ =>
    .chain (.branch _ (.invoke _ _) (.decode _ fun _ => .invoke _ _)) fun _ => .calc _
  | .raise _ _ _ _ =>
    .branch _
      (.chain (.invoke _ _) fun _ => .calc _)
      (.decode _ fun _ => .branch _
        (.decode _ fun _ => .chain (.invoke _ _) fun _ => .calc _)
        (.chain (.invoke _ _) fun _ => .calc _))
  | .align _ => .calc _

def machinePlan (p : Global.Machine t m I K) (b : HeapTree t m)
    (x : Runtime (Fin t) I K (Fin m)) (q : Request (Fin t) (Fin m)) :
    Plan (Global.execute p b x q) :=
  .chain (.calc _) fun r => commandPlan p b r q

end
end FastLDMI.CallTree
