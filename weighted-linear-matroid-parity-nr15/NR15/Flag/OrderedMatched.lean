import NR15.Flag.OrderedBelow

/-! The tight row of a panel only reads the matching price. The
response at lower prices is invisible to the tight contact on the
other side as well. -/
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

theorem source_axis (z : Layer R p s h P) (k : H)
    (g : raw z k (axis F i) ≠ 0) : P₀ (R.hub k) ≤ P₀ i ∧ s (R.hub k) = s i := by
  by_cases t : i = R.hub k
  · subst i; exact ⟨le_rfl,rfl⟩
  rw [raw,LinearMap.comp_apply,z.shear.entry] at g
  have u : z.coeff i ≠ 0 := fun e => g (by simp [coord,e,axis,Ne.symm t])
  have d : Wedge.home R i = R.hub k :=
    by_contradiction fun e => g (by simp [coord,axis,Ne.symm t,Ne.symm e])
  have m := z.shear.same _ u
  rwa [d] at m

namespace Below
variable (c : Below (Drain.before R p h) b x x₀) (u : x ∈ Ordered.zone F (grove R k))
include c

theorem lower (h : raw z k x ≠ 0) : α₀ ≤ b := by
  obtain ⟨i,a,g⟩ := supports h
  exact (source_axis z k g).1.trans (c.bound i a)

theorem color (f : solid s r x) (h : raw z k x ≠ 0) : s (R.hub k) = r := by
  obtain ⟨i,a,g⟩ := supports h
  exact (source_axis z k g).2.trans (f _ a)

include u in
theorem read_le :
    trial z k x₀ = if P₀ (R.hub k) = b then raw z k x else 0 := by
  rw [read z (c.zone u) c.value]
  split
  next t =>
    rw [← Hubs.columns x₀,← Hubs.columns x,map_sum,map_sum]
    apply sum_congr rfl
    intro i _
    by_cases h : x i = 0
    · simp [h,c.exact]
    by_cases d : raw z k (axis F i) = 0
    · simp [d]
    have e : P₀ i = b := le_antisymm (c.bound i h) (t ▸ (source_axis z k d).1)
    rw [c.exact,ite_eq_left e]
  rfl

end Below

theorem matched {A : Wedge.Form F (Fin N → F)} (leg : Wedge.Legal p s A)
    (c : Below p b x x₀) (d : Below p r y y₀) (e : b + r = 0) :
    A.val x₀ y₀ = A.val x y := by
  rw [← Hubs.columns x₀,← Hubs.columns y₀,← Hubs.columns x,← Hubs.columns y]
  simp only [map_sum,LinearMap.sum_apply]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  by_cases h : x i = 0
  · simp [h,c.exact]
  by_cases t : y j = 0
  · simp [t,d.exact]
  by_cases w : A.val (axis F i) (axis F j) = 0
  · simp [w]
  have a := (leg i j w).1
  have v := c.bound i h
  have u := d.bound j t
  rw [c.exact,d.exact,ite_eq_left (show p i = b by omega),ite_eq_left (show p j = r by omega)]

end Shadow
end NR15.Flag.Ordered
