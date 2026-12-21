import WLMI.Generator.Basic.StageFallback
import WLMI.Generator.Basic.StageRecord

/-! # Compiling fixed integral multiplication rules and arbitrary block dimensions -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option linter.dupNamespace false
namespace WLMI.Setup
open Twin (Tree Draw tree)
open Model

theorem Proofs.WLMI.MM.coeffCode (C : Zone) (K : C → Type) [kf : ∀ i, Field (K i)] [kd : ∀ i, DecidableEq (K i)]
    (static_a static_b static_d : ℕ) (static_P : MM.Coeff static_a static_b static_d) :
    Emits C (fun i => tree (_root_.WLMI.MM.coeffCode (K := K i) static_P).program) := by
  apply (Emits.fixed (tree (_root_.WLMI.MM.coeffCode (K := ℚ) static_P).program)).change
  intro i
  let R : Twin.Link ℚ (K i) := ⟨fun _ _ => True,fun _ => .unit⟩
  exact (Twin.Proofs.WLMI.MM.coeffCode R static_P).same

stage_code WLMI.MM.lowIndex
stage_fixed WLMI.MM.coeffAt [a,b,d,P]
stage_code WLMI.MM.sigma
stage_code WLMI.MM.packIndex
stage_fixed WLMI.MM.encode [a,b,d,P]
stage_code WLMI.MM.highIndex
stage_fixed WLMI.MM.decode [a,b,d,R]
stage_code WLMI.MM.elementary
stage_fixed WLMI.MM.joinProduct [a,b,c,d,F]

end WLMI.Setup
