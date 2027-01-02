import NR15.Flag.OrderedStripe

/-! A shadow can differ from the true column in strictly lower
price coordinates. Equality is imposed at the named grade only.
This allows a high physical correction to be discarded while still
using the same solver and the same ledger. -/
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


structure Below (p : Fin N → ℤ) (b : ℤ) (x x₀ : Fin N → F) : Prop where
  bound : ∀ i, x i ≠ 0 → p i ≤ b
  exact : ∀ i, x₀ i = if p i = b then x i else 0

namespace Below
variable (c : Below p b x x₀)

theorem same (t : solid p b x) : Below p b x x :=
  ⟨fun i e => (t _ e).le,fun i => by
    split
    · rfl
    next q => exact by_contradiction fun e => q (t _ e)⟩

include c in
theorem value : solid p b x₀ := by
  intro i n
  exact by_contradiction fun e => n ((c.exact i).trans (ite_eq_right e))

include c in
theorem zone {T : Set (Fin N)} (u : x ∈ NR15.Flag.Ordered.zone F T) :
    x₀ ∈ NR15.Flag.Ordered.zone F T := by
  apply zone_iff.mpr
  intro i n
  exact zone_iff.mp u i (by_contradiction fun e => n (by simp [c.exact,not_ne_iff.mp e]))

theorem linear {I : Type} [Fintype I] {q : I → ℤ} {X X₀ : I → Fin N → F}
    {v : I → F} (m : ∀ i, Below p (q i) (X i) (X₀ i)) (u : solid q b v) :
    Below p b (Wedge.extend X v) (Wedge.extend X₀ v) := by
  constructor
  · intro j h
    change (∑ i, v i • X i) j ≠ 0 at h
    rw [Finset.sum_apply] at h
    obtain ⟨i,_,e⟩ := exists_ne_zero_of_sum_ne_zero h
    rw [Pi.smul_apply,smul_eq_mul] at e
    exact ((m i).bound _ (right_ne_zero_of_mul e)).trans_eq (u i (left_ne_zero_of_mul e))
  intro j
  change (∑ i, v i • X₀ i) j = if p j = b then (∑ i, v i • X i) j else 0
  rw [Finset.sum_apply,Finset.sum_apply,← Finset.sum_const_zero (s:=univ (α:=I)) (M:=F),← Finset.sum_ite_irrel]
  apply sum_congr rfl
  intro i _
  by_cases h : v i = 0
  · simp [h]
  simp only [Pi.smul_apply,(m i).exact,u i h]
  split <;> simp

end Below
end Shadow
end NR15.Flag.Ordered
