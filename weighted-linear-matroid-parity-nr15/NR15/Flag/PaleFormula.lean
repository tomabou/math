import NR15.Flag.OrderedRatedLeaf

/-! Four-generator calculation for attaching a white pair at a
retained stem. The single heavy-only contribution is untouched.
Any contribution of a new pair has only its two coordinates. -/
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

def twin (u v : N → F) (a b : F) : N → F := a • v - b • u

theorem raw_one (A : Wedge.Form F (N → F)) (d : Dual F (N → F)) (u v : N → F) :
    test A d (gen F u * gen F v) = twin u v (d u) (d v) := by
  rw [NR15.Tier.Tree.test,LinearMap.comp_apply,A.two,Algebra.algebraMap_eq_smul_one,map_add,map_smul,
    response_pair]
  simp [response,twin]

theorem bare (d : Dual F (N → F)) (h z u v : N → F) :
    response d (gen F h * (gen F z * (gen F u * gen F v))) = 0 := by
  rw [response_gen,first_gen,cut_gen,map_sub]
  simp only [map_mul,vac_gen,zero_mul,map_smul,smul_eq_mul]
  simp

theorem wedge_pair (d : Dual F (N → F)) (u v : N → F) :
    cut d (gen F u * gen F v) = gen F (twin u v (d u) (d v)) := by
  rw [cut_gen,CliffordAlgebra.contractLeft_ι,Algebra.algebraMap_eq_smul_one,mul_smul_comm,mul_one]
  simp [twin]

theorem three (q : A.val u v = 0) (z : N → F) :
    A.C (gen F z * (gen F u * gen F v)) =
      gen F z * (gen F u * gen F v) + gen F (twin u v (A.val z u) (A.val z v)) := by
  rw [A.expand,A.two,q,map_zero,add_zero,wedge_pair]
end NR15.Flag.Ordered.Pale
