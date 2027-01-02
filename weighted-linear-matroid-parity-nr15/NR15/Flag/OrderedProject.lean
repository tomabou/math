import NR15.Flag.OrderedShadow

/-! Formula for a single inherited column at a closure.
The same linear combination is used on every external row. -/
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

theorem outside (f : Fin N → F) (u : x ∈ Area) (n : i ≠ R.hub k) :
    offsetMap (Wedge.home R) f x i = x i := by
  rw [← Hubs.columns x,map_sum,Finset.sum_apply,Finset.sum_apply]
  apply sum_congr rfl
  intro j _
  by_cases e : x j = 0
  · simp [e]
  have t : R.ofAxis j = k := zone_iff.mp u j e
  rw [map_smul,offset_axis]
  simp [Wedge.home,t,axis,n]

theorem projection (z : Layer R p s h P) (u : x ∈ Area) (d : trial z k x = 0) :
    back z (z.L₀ x) = x - raw z k x • axis F (R.hub k) := by
  have e : z.L₀ x = z.L x - raw z k x • axis F (R.hub k) := by
    funext i
    by_cases t : i = R.hub k
    · subst i
      change z.L₀ x _ = z.L x _ - (raw z k x • axis F (R.hub k)) (R.hub k)
      change z.L₀ x (R.hub k) = 0 at d
      rw [d]
      simp [raw,coord,axis]
    rw [Peel.L₀,outside _ u t,Pi.sub_apply,Peel.L,outside z.coeff u t]
    simp [axis,t]
  rw [e,map_sub,map_smul,back_axis,(reverse z).2 x]

theorem linear (E : (Fin N → F) →ₗ[F] V) (z : Layer R p s h P)
    (u : x ∈ Area) (d : trial z k x = 0) :
    (E.comp (back z)) (z.L₀ x) =
      E x - raw z k x • E (axis F (R.hub k)) := by
  rw [LinearMap.comp_apply,projection z u d,map_sub,map_smul]

end Shadow
end NR15.Flag.Ordered
