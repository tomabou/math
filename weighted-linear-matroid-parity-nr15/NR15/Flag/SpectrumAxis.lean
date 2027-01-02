import NR15.Flag.SpectrumAction

/-! Physical columns use the same interval as the flag arms. -/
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

variable {x₀ y₀ : Fin N → F} {t : ℤ}

local notation "α₀" => Drain.before R p h (R.hub k)
local notation "len" => ((Prod.fst (h (R.hub k)) : ℕ) : ℤ)


local notation "head₀" => R.hub k
local notation "A₀" => axis F (R.hub k)


variable (m : Copy R (Drain.before R p h) s k (R.hub k) y)
    (a : Loaded R s p h P)
    (w : Copy R (Drain.before R p h) s k i x)
    (at₀ : R.ofAxis i = k)
    (away : i ≠ R.hub k)

include a w at₀ away
theorem base_align (z : Layer R p s h P) :
    Below p (P₀ i - len) (trim z k (P₀ i) x) (axis F i) := by
  constructor
  · intro j h
    by_cases e : j = head₀
    · subst j
      have e : ¬ P₀ i ≤ p head₀ + len := fun t => h (at_top z t)
      omega
    rw [trim_at z w.here e] at h
    have v := w.shown.bound _ h
    have d := lower_price a j (k:=k) (zone_iff.mp w.here _ h) e
    omega
  intro j
  by_cases e : j = head₀
  · subst j
    rw [show axis F i head₀ = 0 by simp [axis,Ne.symm away]]
    split
    next u => exact (at_top z (by omega)).symm
    rfl
  rw [trim_at z w.here e,w.shown.exact]
  by_cases t : x j = 0
  · simp [t]
  have d := lower_price a j (k:=k) (zone_iff.mp w.here _ t) e
  split_ifs <;> first | rfl | omega

include m
theorem Copy.ascend (z : Layer R p s h P) :
    Copy R p s k i (amend z k y (P₀ i) x) := by
  refine ⟨amend_zone m w.here z,amend_color m a w.here w.shown z w.color,?_⟩
  have t := amend_align m a w.shown z (base_align a w at₀ away z)
  have h₀ : P₀ i - len = p i := by have := lower_price a i at₀ away; omega
  rw [h₀] at t
  exact t

end Shadow
end NR15.Flag.Ordered

