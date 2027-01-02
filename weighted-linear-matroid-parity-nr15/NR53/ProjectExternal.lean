import NR53.OpenMix
import NR53.CrossForm

/-! P.21.1 for an opening. Extend the entrywise formula to arbitrary vectors whose old supports are disjoint. Internal contacts never enter this identity. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Skew.Hubs
open Matrix Finset Classical
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I]
  [Fintype U] {D : Family F I U} {R : Hubs D H} {E : R.Resolution}
  {i j : I} {k l : H}
  {V G : Type} [Fintype V] {C : Family F I V} {S : Hubs C G}
  {g : Guide E}
  {B : Matrix I I F} {c : I → F} {p : I → ℤ} {u : ℤ} {t : ℕ}
open Wedge
variable {J H' : Type} [Fintype J] {T : Family F I J} {Y : Hubs T H'}
  {x y z : I → F}

def Apart (a : I → G) (x y : I → F) :=
  ∀ i j, x i ≠ 0 → y j ≠ 0 → a i ≠ a j

theorem columns (x : I → F) : (∑ i, x i • axis F i) = x := by
  ext j
  simp [Finset.sum_apply,axis,Pi.single_apply]

theorem exterior (q : Opening Y S) (l : Apart S.ofAxis x y) :
    x ⬝ᵥ T.B *ᵥ y = q.lift x ⬝ᵥ C.B *ᵥ q.lift y := by
  change (matrixForm T.form).val x y = (matrixForm C.form).val (q.lift x) (q.lift y)
  rw [← columns x,← columns y]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply]
  apply sum_congr rfl
  intro j _
  by_cases e : y j = 0
  · simp [e]
  congr 1
  apply sum_congr rfl
  intro i _
  by_cases v : x i = 0
  · simp [v]
  rw [← q.total i j,q.separate _ _ (l _ _ v e),zero_add]

end NR53.Skew.Hubs
