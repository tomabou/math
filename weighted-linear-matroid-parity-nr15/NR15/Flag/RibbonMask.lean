import NR15.Flag.RibbonBack

/-! Projection after pulling down a finished arm gives the exact
pair test at this layer. It is unnecessary to expose the trial
on each old arm as a separate numerical row. -/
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

namespace Below


include inside lower free
theorem fixed (z : Layer R p s h P) (t : α₀ ≤ b → α₀ = b) :
    raw z k x - x head₀ = trial z k x₀ := by
  have e := lower
  have m : x head₀ = 0 := by
    by_contra q
    have w := e.bound _ q
    have c := t w
    rw [e.exact,ite_eq_left c] at free
    exact q free
  rw [m,sub_zero,e.read_le inside]
  split
  · rfl
  next r => exact by_contradiction fun q => r (t (e.lower q))

theorem corrected (z : Layer R p s h P) :
    Below P₀ b (back z x) (x₀ - trial z k x₀ • headAxis) := by
  have e := lower
  rw [inverse inside]
  constructor
  · intro i r
    by_cases t : i = head₀
    · subst i
      by_contra d
      have h : x head₀ = 0 := by_contradiction fun v => d (e.bound _ v)
      have c : raw z k x = 0 := by_contradiction fun v => d (e.lower v)
      exact r (by simp [c,h])
    simp [axis,t] at r
    exact e.bound _ r
  intro i
  by_cases t : i = head₀
  · subst i
    by_cases g : α₀ = b
    · rw [fixed inside lower free z (fun _ => g)]
      rw [ite_eq_left g,Pi.sub_apply,Pi.sub_apply,e.exact,ite_eq_left g]
    have e₀ := e.read_le (z:=z) inside
    rw [ite_eq_right g] at e₀
    rw [e₀,zero_smul,sub_zero,e.exact]
    simp [g]
  simp [axis,t,e.exact]

end Below
end Shadow
end NR15.Flag.Ordered

