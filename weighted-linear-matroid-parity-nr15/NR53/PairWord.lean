import NR53.Mirror
import NR53.StayLeaf

/-! The scalar test for inserting a pair is the two-row test.
The sign is valid also in characteristic two. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Wedge
open Matrix Finset Module Skew
variable {F I H G : Type} [Field F] [Fintype I] [DecidableEq I]
  {a : I → G} {A B C : Form F (I → F)} {P Q T : FamilyOut F I}
  {Z : Set I} {w : ℤ} {x : Ext F (I → F)}

variable {i j : I} {K : Matrix I I F} {u : ℤ}

theorem dual_axis (h : Alt K) (i : I) :
    (matrixForm h).val (axis F i) = dotProductEquiv F I (K i) := by
  apply (Pi.basisFun F I).ext
  intro j
  rw [Pi.basisFun_apply]
  change (matrixForm h).val (axis F i) (axis F j) = K i ⬝ᵥ axis F j
  rw [matrix_at,dot_axis]

end NR53.Wedge
