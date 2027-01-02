import NR15.Flag.PaleFour

/-! After dropping the retained stem, every new answer is a
two-coordinate vector. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Pale
open NR53 NR53.Wedge NR53.Wedge.Recover NR53.Skew NR15.Root.Tags
  NR15.Tier.Tree NR15.Flag.Pf.Tag.Setting Finset Module
open scoped Classical
variable {F N H : Type} [Field F] [DecidableEq N] [Fintype N]
  {A : Wedge.Form F (N → F)} {d : Dual F (N → F)} {L : (N → F) →ₗ[F] (N → F)}
  {j : N} {h x y z u v : N → F} {s : N → ℤ}

def light (A : Wedge.Form F (N → F)) (d : Dual F (N → F)) (h z u v : N → F) :=
  twin u v (A.val z u - d z * A.val h u) (A.val z v - d z * A.val h v)

theorem projection (q : A.val u v = 0) (p : A.val h z = 0) (e : d h = 1)
    (a : L h = 0) (t : L u = u) (w : L v = v) (b : d (paired A h u v) = 0) :
    L (test A d (gen F h * gen F z * (gen F u * gen F v))) =
      light A d h z u v := by
  rw [four q p,e,b,twin,twin,one_smul,zero_smul,sub_zero,map_sub,map_sub,map_smul,a,
    smul_zero,sub_zero,map_smul,paired,paired,straight t w,straight t w]
  simp only [light,twin,sub_smul,smul_sub,mul_smul]
  abel
end NR15.Flag.Ordered.Pale
