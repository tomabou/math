import NR15.Flag.OrderedRatedIndex

/-! Specialize the reindexing to a source list on the full
output sequence. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.TF
open NR53 NR15.Root.Flag NR15.Tier Finset Submodule Module
open scoped Classical
variable {F I V A : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  [AddCommGroup V] [Module F V]
  {h : I → I} {ρ : I → ℕ} {w : Sequence I F}
  {R : Menu I F} {rel : A → A → Prop} {raw : A → V}
  {embed : (I → F) →ₗ[F] V} {encode : A → Finset I}
  {x : Dual F V} {i j : Fin w.length}



variable {N L : Type} [Fintype N] [DecidableEq N] [DecidableEq L]
  {Q : NR53.Wedge.Recover.Tagged F N L} {j : N}
  {f : Fin w.length → N → F} {l : Fin w.length → Finset L}

theorem finished (e : ∀ i, i ∈ kept embed w)
    (a : Ranked F (applyAt Q) (code j none (extra 0 (f ∘ Subtype.val)))
      (extra ∅ (l ∘ Subtype.val)) (aboveRank (rank embed w))) :
    Ranked F (applyAt Q) (code j none (extra 0 f)) (extra ∅ l) (place w.length) := by
  have b := ranked_ledger (f:=f) (l:=l ∘ Subtype.val) e a
  have h : (l ∘ Subtype.val) ∘ sequence e = l := rfl
  rwa [h] at b

end NR15.Flag.Ordered.TF
