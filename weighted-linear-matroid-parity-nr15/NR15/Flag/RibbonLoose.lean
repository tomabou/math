import NR15.Flag.RibbonPort

/-! At an intermediate end of a compressed run the projected
shadow may have a pivot component of the boundary price. One
positive opening makes that component strictly cheaper. -/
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

variable {x₀ y₀ : Fin N → F}



local notation "head₀" => (R.hub k)
local notation "α₀" => (Drain.before R p h head₀)
local notation "headAxis" => (axis F head₀)
local notation "age" => ((Prod.fst (h head₀) : ℕ) : ℤ)

variable (a : Loaded R s p h P)
    (inside : x ∈ Ordered.zone F (grove R k))
    (shown : Below p (b-((h (R.hub k)).1:ℤ)) x x₀)
    (free : x₀ (R.hub k) = 0)



structure Loose (j : Fin N) (p : Fin N → ℤ) (b : ℤ) (x x₀ : Fin N → F) : Prop where
  bound : ∀ i, x i ≠ 0 → p i ≤ b
  exact : ∀ i, i ≠ j → x₀ i = if p i = b then x i else 0

theorem Below.relax (u : Below p b x x₀) (i : Fin N) : Loose i p b x x₀ :=
  ⟨u.bound,fun l _ => u.exact l⟩

namespace Loose

variable (t : Loose (R.hub k) p (b-((h (R.hub k)).1:ℤ)) x x₀)
    (pos : 0 < (h (R.hub k)).1)

include a inside t pos free
theorem earlier : Below P₀ b x x₀ := by
  constructor
  · intro i u
    have v := t.bound _ u
    by_cases m : i = head₀
    · subst i; rw [upper_price]; omega
    rw [lower_price a _ (zone_iff.mp inside i u) m]
    omega
  intro i
  by_cases m : i = head₀
  · subst i
    rw [free]
    split
    next w =>
      rw [upper_price] at w
      exact by_contradiction fun v => by have := t.bound _ (Ne.symm v); omega
    rfl
  rw [t.exact i m]
  by_cases q : x i = 0
  · simp [q]
  rw [lower_price a i (zone_iff.mp inside i q) m]
  split_ifs <;> first | rfl | omega

theorem open_layer (z : Layer R p s h P) :
    Loose head₀ P₀ b (back z x) x₀ := by
  have r := Below.corrected inside (earlier a inside free t pos) free z
  refine ⟨r.bound,?_⟩
  intro i m
  rw [← r.exact]
  simp [axis,m]

end Loose
end Shadow
end NR15.Flag.Ordered

