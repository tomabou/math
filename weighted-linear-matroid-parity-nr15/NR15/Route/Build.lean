import NR15.Route.Budget
import NR15.Tier.NvDay
import NR15.Spine.Finish

set_option autoImplicit false
noncomputable section
namespace NR15

open NR53 NR15.Anchor NR15.Tune

/-- The middle range runs the same funded loop at all widths.  One half
of its exponent margin is for the inner algebraic routines and the other
half absorbs the counter, width and history factors. -/
theorem Route.constructed (F : Type) [Field F] [DecidableEq F] : Spine.Built F := by
  intro δ pd half n
  obtain ⟨a,an,ac,ok⟩ := Design.choose n 2 (show 0 < δ / 2 by linarith) (by linarith)
  obtain ⟨p⟩ := tools_exist F ok.pos (ok.small.trans (by norm_num))
  have e := Route.stack_funded p ok ac.ge (Route.paid_work p ok)
  rw [an,show δ/2+δ/2 = δ by ring] at e
  refine ⟨_,_,_,13,1,2,0,e,fun t => ?_⟩
  rw [pow_zero,mul_one]
  exact le_rfl

/-- A single audited algorithm for every positive exponent margin,
including the original pairing, row dimension and integer weights. -/
theorem solved (F : Type) [Field F] [DecidableEq F] (ε : ℝ) (pos : 0 < ε) : Goal F ε :=
  Spine.solve (Route.constructed F) pos

end NR15

