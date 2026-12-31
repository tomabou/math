import NR53.DelayedChain

/-! For a genuine fusion the number of participating components is exactly one more than the decrease of their count. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Skew.Hubs.Delayed
open Matrix Finset Classical
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I]
  [Fintype U] {D : Family F I U} {R : Hubs D H} {E : R.Resolution}
  {M N : Table F H I} {i j : I} {k l a : H} {x : I → F}
  {A : Set I} {P d : I → Prop} {t r : ℕ} {u v w : Desk F H I}

/-! Coarsening and group counts for all wake, pressure and post transitions. -/
def Competent (E : R.Resolution) (u : Desk F H I) :=
  Frame E u.M u.L u.order ∧ Fresh u.L u.order u.next

end NR53.Skew.Hubs.Delayed
