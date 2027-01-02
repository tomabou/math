import NR15.Flag.OrderedBox
import NR15.Flag.OrderedUnit

/-! Move the slot indices into the order used by the output array. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered
open NR53 NR53.Wedge NR53.Wedge.Recover NR53.Skew NR15.Root.Tags
  NR15.Tier.Tree NR15.Flag.Pf.Tag.Setting Finset
open scoped Classical
variable {F N H D : Type} [Field F] [Fintype N] [DecidableEq N] [DecidableEq D]
  {Q : H → Tagged F N D} {m t : H} {S T R : Set H}
  {pay : D → ℤ} {own : H → Set D} {w b : ℤ} {stem : H → N}
  {X Y : Channel F N} {B : Finset D}
  {P : Tagged F N D} {M : Channel F N →ₗ[F] Channel F N} {j : N}


open Submodule
variable {I C : Type} [DecidableEq I] [DecidableEq C]
    {l : I} {o : C} {v : I → N → F} {g : I → Finset D} {r : I → ℕ}

theorem Box.reindex (b : Box P j l v g r) (e : C ≃ I) (h : e o = l) :
    Box P j o (v ∘ e) (g ∘ e) (r ∘ e) := by
  subst l
  have eq : code j o (v ∘ e) = code j (e o) v ∘ e := by
    funext i
    simp [code]
  let raw := code j (e o) v
  have u (i : C) : high F (raw ∘ e) (r ∘ e) i = high F raw r (e i) := by
    unfold high
    congr 1
    ext x
    constructor
    · rintro ⟨k,t,rfl⟩
      exact ⟨_,t,rfl⟩
    rintro ⟨k,t,rfl⟩
    obtain ⟨k,rfl⟩ := e.surjective k
    exact ⟨k,t,rfl⟩
  refine ⟨?_,?_,b.order.comp e.injective,fun i d => b.last _ (e.injective.ne d),
    fun i => (b.clear _).trans e.injective.eq_iff,b.empty,fun _ => b.free _⟩
  · rw [eq]
    refine ⟨fun i => b.terms.actual _,?_,?_,?_⟩
    · intro i x t
      rw [u]
      exact b.terms.leading _ _ t
    · intro i B x t d
      rw [u]
      exact b.terms.strict _ _ _ t d
    intro B x t
    rw [Set.range_comp,Set.range_eq_univ.mpr e.surjective,Set.image_univ]
    exact b.terms.full _ _ t
  rw [eq]
  exact b.indep.comp _ e.injective

end NR15.Flag.Ordered
