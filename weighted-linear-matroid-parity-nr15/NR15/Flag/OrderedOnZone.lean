import NR15.Flag.OrderedDisplay

/-! Equality of a cross contact at the matching total price. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
open NR15.Root.Tags NR15.Tier.Tree
open scoped Classical
variable {F : Type} [Field F] {N : ℕ}
  {p s : Fin N → ℤ} {h : Fin N → Pile F}
  {U H : Type} {D : Skew.Family F (Fin N) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin N)}
  {L : Type} [DecidableEq L]
  {z : Layer R p s h P} {q : z.Tops → Tagged F (Fin N) L}
  {k : H} {T : Set H} {i : Fin N}


open NR15.Root Submodule
variable {K : Type} {τ : Reprice.Task K N}
    {A : Matrix (Fin N) (Fin N) F} {f : L → K} {pay : L → ℤ}
    {Q : H → Tagged F (Fin N) L}

namespace Shadow
open TF
variable {V : Type} [AddCommGroup V] [Module F V] {B : Wedge.Form F V}
  {E : (Fin N → F) →ₗ[F] V}
  {x y : Fin N → F} {l : H} {b r : ℤ}
local notation "P₀" => Drain.before R p h
local notation "Area" => zone F (grove R k)

variable {x₀ y₀ : Fin N → F} {t w : ℤ}

variable (g : Remote B E R)
    (leg : Wedge.Legal p s (matrixForm D.form))
    (d : k ≠ l)
    (u : x ∈ zone F (grove R k)) (v : y ∈ zone F (grove R l))

include g d u v in
theorem on_zone :
    B.val (E x) (E y) = (matrixForm D.form).val x y := by
  rw [← Hubs.columns x,← Hubs.columns y]
  simp only [map_sum,LinearMap.sum_apply]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  by_cases h : x i = 0
  · simp [h]
  by_cases t : y j = 0
  · simp [t]
  have diff : R.ofAxis i ≠ R.ofAxis j := by
    rw [show R.ofAxis i = k from zone_iff.mp u i h,show R.ofAxis j = l from zone_iff.mp v j t]
    exact d
  simp [g i j diff,matrix_at]

include g leg d u v in
theorem same_value (bx : Below p b x x₀) (by' : Below p r y y₀) (h : b+r = 0) :
    B.val (E x₀) (E y₀) = B.val (E x) (E y) := by
  rw [on_zone g d (bx.zone u) (by'.zone v),on_zone g d u v]
  exact matched leg bx by' h

end Shadow
end NR15.Flag.Ordered
