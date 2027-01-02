import NR15.Flag.OrderedTrim

/-! Trimming is compatible with all future tight comparisons. -/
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

local notation "len" => ((Prod.fst (h (R.hub k)) : ℕ) : ℤ)

theorem trim_above (z : Layer R p s h P) (a : Loaded R s p h P) (u : x ∈ Area)
    (c : Below P₀ b x x₀) (silent : trial z k x₀ = 0) :
    Below p (b-len) (trim z k b x) (z.L₀ x₀) := by
  constructor
  · intro i v
    by_cases t : i = R.hub k
    · subst i
      have e : ¬ b ≤ p (R.hub k) + len := fun d => v (at_top z d)
      omega
    rw [trim_at z u t] at v
    have w := c.bound _ v
    have d := lower_price a i (k:=k) (zone_iff.mp u _ v) t
    omega
  intro i
  by_cases t : i = R.hub k
  · subst i
    change z.L₀ x₀ (R.hub k) = 0 at silent
    rw [silent]
    split
    next m => exact (at_top z (by omega)).symm
    rfl
  rw [trim_at z u t,Peel.L₀,outside _ (c.zone u) t,c.exact]
  by_cases u₀ : x i = 0
  · simp [u₀]
  have d := lower_price a i (k:=k) (zone_iff.mp u _ u₀) t
  split_ifs <;> first | rfl | omega

end Shadow
end NR15.Flag.Ordered
