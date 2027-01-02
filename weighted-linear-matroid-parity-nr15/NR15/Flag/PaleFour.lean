import NR15.Flag.PaleFormula

/-! Compute the two visible terms using a single response per ordered
black arm. No same-colour cross contact is needed. -/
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

def paired (A : Wedge.Form F (N → F)) (z u v : N → F) :=
  twin u v (A.val z u) (A.val z v)

theorem four (q : A.val u v = 0) (p : A.val h z = 0) (d : Dual F (N → F)) :
    test A d (gen F h * gen F z * (gen F u * gen F v)) =
    twin h (paired A z u v) (d h) (d (paired A z u v)) -
      twin z (paired A h u v) (d z) (d (paired A h u v)) := by
  rw [NR15.Tier.Tree.test,LinearMap.comp_apply,mul_assoc,A.expand,three q,map_add (cut (A.val h)),mul_add,cut_gen,p,
    zero_smul,zero_sub,wedge_pair,CliffordAlgebra.contractLeft_ι,
    Algebra.algebraMap_eq_smul_one]
  have m : response d 1 = 0 := by simp [response]
  rw [map_add,map_add,map_add,bare,response_pair,map_neg,response_pair,map_smul,m,
    smul_zero,add_zero,zero_add,← sub_eq_add_neg]
  rfl

theorem straight (t : L u = u) (w : L v = v) (a b : F) :
    L (twin u v a b) = twin u v a b := by simp [twin,t,w]
end NR15.Flag.Ordered.Pale
