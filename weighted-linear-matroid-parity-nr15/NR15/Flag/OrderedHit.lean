import NR15.Flag.OrderedFocus
import NR15.Flag.OrderedTF

/-! The first nonvanishing position of a heavy coordinate
is determined by the sequence. Only there must a higher arm
be known to fail. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered
open NR53 NR15.Tier Finset Submodule Module
open scoped Classical
variable {F J M V K I D : Type} [Field F] [LinearOrder K]
  [AddCommGroup M] [Module F M] [AddCommGroup V] [Module F V]
  {v : I → V} {key : I → K} {i : I} {x y z : V}
  {P W : Submodule F V}
variable [DecidableEq D]
  {real : Finset D → V → Prop} {label : I → Finset D} {rank : I → ℕ}
  {blank : I} {B : Finset D}
variable {A : Type} {ord : A → A → Prop} {raw : A → V}
   {src : I → A} {w : I → V}


theorem Trace.first_hit [Fintype I] (a : Trace F ord raw src w rank) (e : Dual F V)
    {u : A} (b : e (raw u) ≠ 0) :
    ∃ i, e (w i) ≠ 0 ∧ Quiet w rank i e := by
  let s := univ.filter (fun i => e (w i) ≠ 0)
  have p : s.Nonempty := by
    by_contra n
    have z : span F (Set.range w) ≤ LinearMap.ker e := by
      apply span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact by_contradiction fun m => n ⟨j,mem_filter.mpr ⟨mem_univ _,m⟩⟩
    exact b (z (a.full u))
  obtain ⟨i,h,t⟩ := exists_max_image s rank p
  exact ⟨i,(mem_filter.mp h).2,fun j q => by_contradiction
    fun m => q.not_ge (t j (mem_filter.mpr ⟨mem_univ _,m⟩))⟩

namespace TF
open NR53.Skew NR15.Root NR15.Root.Flag
variable [Fintype I] [DecidableEq I] [DecidableEq F]

def Priority (K : Matrix I I F) (h : I → I) (f : I → F)
    (ρ : I → ℕ) (w : Sequence I F) (heavy : I → Prop) :=
  ∀ P v D, w = P ++ v :: D → ∀ i, heavy i → Lost (axis F i) P → v.1 i ≠ 0 →
    ∀ e, Lost e P → e ⬝ᵥ v.1 ≠ 0 → ∀ j, heavy j → ρ i < ρ j →
      ∀ X, Path.Choice h id X → j ∈ X → ¬ Hit K X f e

end TF
end NR15.Flag.Ordered
