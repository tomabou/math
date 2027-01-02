import NR15.Flag.OrderedShadow

/-! Storing only one complete form is enough. Across distinct parts
it computes the external contact. Within a newly closed part the
same form supplies the local contact by restricting to different
children. -/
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
variable {u n : ℕ} {K : Type} {τ : Reprice.Task K N}
    {A : Matrix (Fin N) (Fin N) F} {f : L → K} {pay : L → ℤ}
    {Q : H → Tagged F (Fin N) L}

namespace Shadow
open TF
variable {V : Type} [AddCommGroup V] [Module F V] {B : Wedge.Form F V}
  {E : (Fin N → F) →ₗ[F] V}
  {x y : Fin N → F} {l : H} {b r : ℤ}
local notation "P₀" => Drain.before R p h
local notation "Area" => zone F (grove R k)

def Remote (B : Wedge.Form F V) (E : (Fin N → F) →ₗ[F] V)
    (R : Hubs D H) :=
  ∀ i j, R.ofAxis i ≠ R.ofAxis j → B.val (E (axis F i)) (E (axis F j)) = D.B i j

theorem self : Remote (matrixForm D.form) LinearMap.id R :=
  fun i j _ => matrix_at D.form i j

variable (a : Remote B E z.hubs)

include a in
theorem external (t : R.ofAxis i ≠ R.ofAxis (R.hub k)) :
    ∀ j, R.ofAxis j = k → B.val (E (axis F i)) (E (axis F j)) =
      (matrixForm D.form).val (z.L (axis F i)) (z.L (axis F j)) := by
  intro j r
  rw [R.own] at t
  have n : R.ofAxis i ≠ R.ofAxis j := by rwa [r]
  have e : z.hubs.ofAxis i ≠ z.hubs.ofAxis j := by
    intro u
    exact n ((z.belongs _).symm.trans ((congrArg z.boss u).trans (z.belongs _)))
  rw [a i j e]
  change z.mat i j = _
  change (matrixForm z.K_alt).val (axis F i) (axis F j) +
    (matrixForm D.form).val (z.L (axis F i)) (z.L (axis F j)) = _
  rw [matrix_at,Peel.K,Matrix.of_apply,ite_eq_right n,zero_add]

include a in
theorem law (u : x ∈ Area) (v : y ∈ zone F (grove R l)) (n : k ≠ l) :
    B.val (E x) (E y) = (matrixForm D.form).val (z.L x) (z.L y) := by
  rw [← Hubs.columns x,← Hubs.columns y]
  simp only [map_sum,LinearMap.sum_apply]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  by_cases t : x i = 0
  · simp [t]
  by_cases r : y j = 0
  · simp [r]
  have a₀ : R.ofAxis i = k := zone_iff.mp u i t
  have a₁ : R.ofAxis j = l := zone_iff.mp v j r
  have e : R.ofAxis i ≠ R.ofAxis (R.hub l) := by rw [a₀,R.own]; exact n
  simp [map_smul,external a e _ a₁]

include a in
theorem lift : Remote B (E.comp (back z)) R := by
  intro i j t
  rw [LinearMap.comp_apply,LinearMap.comp_apply]
  have v (i : Fin N) : back z (axis F i) ∈ zone F (grove R (R.ofAxis i)) :=
    back_zone z (atom (show R.ofAxis i = R.ofAxis i from rfl))
  rw [law a (v i) (v j) t,(reverse z).1 _,(reverse z).1 _,matrix_at]

end Shadow
end NR15.Flag.Ordered
