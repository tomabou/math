import NR15.Flag.SpectrumPin

/-! Price alignment for a physical axis or a flag arm after the
same clipped update. -/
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

local notation "α₀" => Drain.before R p h (R.hub k)
local notation "len" => ((Prod.fst (h (R.hub k)) : ℕ) : ℤ)


local notation "head₀" => R.hub k
local notation "A₀" => axis F (R.hub k)


def amend (z : Layer R p s h P) (k : H) (y : Fin N → F) (b : ℤ) (x : Fin N → F) :=
  z.L x - adjustAt z k b x • z.L y

theorem amend_eq (z : Layer R p s h P) (k : H) :
    back z (amend z k y b x) = x - adjustAt z k b x • y := by
  rw [amend,map_sub,map_smul,(reverse z).2 _,(reverse z).2 _]

variable (m : Copy R (Drain.before R p h) s k (R.hub k) y)
    (a : Loaded R s p h P)
    (u : x ∈ Ordered.zone F (grove R k))
    (c : Below (Drain.before R p h) b x x₀)
include m
include u in
theorem amend_zone (z : Layer R p s h P) : amend z k y b x ∈ Area :=
  (zone F (grove R k)).sub_mem (raw_zone z u) ((zone F (grove R k)).smul_mem _
    (raw_zone z m.here))

include a c
theorem amend_difference (z : Layer R p s h P) (u : amend z k y b x i ≠ trim z k b x i) :
    p i < b - len := by
  have h₀ : adjustAt z k b x ≠ 0 := fun e => u (by rw [amend,trim,e,zero_smul,zero_smul])
  have h₁ : z.L y i ≠ A₀ i := by
    intro h
    apply u
    simp only [amend,trim,Pi.sub_apply,Pi.smul_apply,h]
  have := (pivot_paid z c h₀).1
  have := m.cheap a z _ h₁
  omega

theorem amend_align (z : Layer R p s h P) {v : Fin N → F}
    (t : Below p (b-len) (trim z k b x) v) :
    Below p (b-len) (amend z k y b x) v := by
  constructor
  · intro i h
    by_cases d : amend z k y b x i = trim z k b x i
    · exact t.bound i (d ▸ h)
    exact (amend_difference m a c z d).le
  intro i
  rw [t.exact]
  split
  next e => exact (by_contradiction (fun h => e.not_lt (amend_difference m a c z (Ne.symm h))))
  rfl

include u
theorem amend_color (z : Layer R p s h P) (f : solid s r x) :
    solid s r (amend z k y b x) := by
  intro i h
  by_cases d : amend z k y b x i = trim z k b x i
  · exact trim_shade z u f c _ (d ▸ h)
  have h₀ : adjustAt z k b x ≠ 0 := fun e => d (by rw [amend,trim,e,zero_smul,zero_smul])
  have h₁ : raw z k x ≠ 0 := fun v => h₀ (by simp [adjustAt,v])
  by_cases v : z.L y i = 0
  · have t : i = head₀ := by
      by_contra! e
      exact d (by simp [amend,trim,v,axis,e])
    rw [t]
    exact c.color f h₁
  exact ((m.risen a z).color i v).trans (c.color f h₁)

theorem amend_above (z : Layer R p s h P) (silent : trial z k x₀ = 0) :
    Below p (b-len) (amend z k y b x) (z.L₀ x₀) :=
  amend_align m a c z (trim_above z a u c silent)

end Shadow
end NR15.Flag.Ordered

