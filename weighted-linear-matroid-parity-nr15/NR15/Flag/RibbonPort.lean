import NR15.Flag.RibbonMask

/-! The old arm at the top of a pale batch suffices for all
of its fresh pair tests. The row is filtered at the actual layer
where the pair first joins the common stem. -/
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
local notation "Area" => Ordered.zone F (grove R k)

variable {x₀ y₀ : Fin N → F} {t w : ℤ}



local notation "head₀" => (R.hub k)
local notation "α₀" => (Drain.before R p h head₀)
local notation "headAxis" => (axis F head₀)
local notation "age" => ((Prod.fst (h head₀) : ℕ) : ℤ)

variable (a : Loaded R s p h P)
    (inside : x ∈ Ordered.zone F (grove R k))
    (lower : Below (Drain.before R p h) b x x₀)
    (free : x₀ (R.hub k) = 0)



variable {u v : z.Tops} (same : z.hubs.hub u = R.hub k)
    (home₀ : z.boss u = k) (away : z.boss v = k)
    (diff : u ≠ v) (clean : NoInside R D.B) (remote : Remote B E z.hubs)
    (small : x ∈ Ordered.zone F (grove z.hubs u))


include small home₀
theorem upstairs : x ∈ Area := by
  apply zone_iff.mpr
  intro i h
  exact (z.belongs _).symm.trans ((congrArg z.boss (zone_iff.mp small _ h)).trans home₀)

include same
theorem backwards : back z x ∈ Ordered.zone F (grove z.hubs u) := by
  rw [Below.inverse (upstairs home₀ small)]
  exact sub_mem small ((Ordered.zone F (grove z.hubs u)).smul_mem _
    (atom (by rw [← same]; exact z.hubs.own _)))

include lower free away diff clean remote
theorem projected (c : y ∈ Ordered.zone F (grove z.hubs v)) (f : solid P₀ r y) :
    (Tier.Tree.contact z).val x₀ y - trial z k x₀ * (Tier.Tree.contact z).val headAxis y =
      if b + r = 0 then B.val ((E.comp (back z)) x) (E y) else 0 := by
  have d := Below.corrected (upstairs home₀ small) lower free z
  have m := adjusted_contact clean remote home₀ away diff
    (backwards same home₀ small) c d (Below.same f)
  rw [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul] at m
  exact m

end Shadow
end NR15.Flag.Ordered

