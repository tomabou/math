import NR53.UseStep
import NR53.RecoverTags
import NR53.UsePayment
import NR53.UseAccount

/-! Give every growing head its original support labels. The full transformation and the leading part agree exactly with the unlabelled family after the labels are erased. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Skew.Hubs.Guide
open Matrix Finset Classical Stages Wedge Wedge.Recover
variable {F I U H L : Type} [Field F] [Fintype I] [DecidableEq I]
  [Fintype U] [DecidableEq L] {D : Family F I U} {R : Hubs D H} {E : R.Resolution}
  {B : Matrix I I F} {c : I → F} {p s : I → ℤ} {t : ℕ}
variable (g : Guide E) {Q : H → Tagged F I L} {Y : Set g.Heads} {Z : Finset I}
  {w b : ℤ} {x y : Ext F (I → F)} {J : Finset L}

def stated (h : Alt B) (Q : H → Tagged F I L) (a : g.Heads) : Tagged F I L :=
  if E.full (R.ofAxis a.val) then
    mount g.unitResolution (R.ofAxis a.val) a.val (g.normLine (R.ofAxis a.val))
      (matrixForm h) Q
  else Q (R.ofAxis a.val)

end NR53.Skew.Hubs.Guide
