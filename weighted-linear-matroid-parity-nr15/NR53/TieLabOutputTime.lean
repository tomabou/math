import NR53.TieLabOutputLoop

/-! The terminal pass charges the current read reserve and all output writes. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Flow
open Finset
variable {F : Type} [Field F] [DecidableEq F] {ε : ℝ}

theorem output_meter (q : ℕ) (x : Input F) (s : Mem Bool) :
    (outputCode F).metered q (x,s) =
      (tab false (outputCells x) s,8+outputCells x*(q+3)) := by
  simp only [outputCode,Code.metered,count_meter,output_loop]
  congr 1
  omega

theorem materialize_run (p : Flow F (Input F) (Mem Bool)) (x : Input F) :
    (materialize p).run 0 x =
      let y := p.run 0 x
      ⟨tab false (outputCells x) y.val,
       y.ticks + (8+outputCells x*(y.extra+4)),y.extra,y.valid⟩ := by
  simp only [materialize,run,Code.metered,output_meter,zero_add,true_and,and_true]
  rw [show 1+(p.run 0 x).extra+3 = (p.run 0 x).extra+4 by omega]

end NR53.Flow
