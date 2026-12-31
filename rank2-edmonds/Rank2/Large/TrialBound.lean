import Rank2.Large.Order
import Rank2.Large.Ceiling

/-! Closed numerical, bit-height and work bounds for a single trial.
The returned branch depends on the charged program. -/
set_option autoImplicit false
set_option exponentiation.threshold 10000
noncomputable section
namespace Rank2.Large.Trial
open Matrix Module Run Code Scheme Polynomial

variable {d m r G : ℕ} {I J C : Type} [Fintype I] [Online.Numbered I] [Online.Address I] [Fintype J] [Online.Address J] [Fintype C] [Online.Address C]
  {R Z : ℕ[X]}

namespace Hardware
variable (u : Hardware d m r G R Z) (h : Layout m r I J C)


omit [Online.Address C] in
theorem peak_eq (b : ℕ) :
    peak (u.program h) b = Tame.fineHeight G R Z r d m b := rfl

variable [DecidableEq I] [DecidableEq J] [DecidableEq C]
  {K : Type} [Field K] [DecidableEq K] {b : ℕ} {g : Gauge K}
  {M : Label m C} {D : Instance m I J K} {z : Fin d → K}

def run (M : Label m C) : Flow (Input d m I J) (Point m) Bool :=
  solve (u.program h) M (pow_pos u.one _)

theorem run_ok (hm : M.Valid D.L) (hd : D.Small g b)
    (hz : Stage.Alphabet g b z) (hb : 2 ≤ b) :
    ∃ x f, Verdict D M.S g b (r^2432) (254*r^3184) x f ∧
      Flow.Holds (u.run h M) (height g) (z,D.data) x f
        (11640*r^8768) (Tame.fineHeight G R Z r d m b) := by
  obtain ⟨x,f,hx,hr⟩ := solve_ok (show Ready (u.program h) M g b z D from
    ⟨u.fits h,hm,hd,hz,hb⟩) (pow_pos u.one _)
  refine ⟨x,f,?_,hr.weaken ((u.scaled h).work u.large) (u.peak_eq h b).le⟩
  cases f with
  | false => exact (show response D.L D.C D.R M.S ≤ (u.program h).rate from hx).trans (u.scaled h).rate
  | true => exact hx

end Hardware
end Rank2.Large.Trial
