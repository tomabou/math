import NR15.Flag.OrderedRatedFrame
import NR15.Flag.OrderedPositions
import NR15.Flag.OrderedRatedSorted

/-! Reindexing the candidate table leaves the priority key intact. -/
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



theorem Ranked.reindex (b : Ranked F (applyAt P) (code j l v) g r) (e : C ≃ I) (h : e o = l) :
    Ranked F (applyAt P) (code j o (v ∘ e)) (g ∘ e) (r ∘ e) := by
  subst l
  have eq : code j o (v ∘ e) = code j (e o) v ∘ e := by
    funext i
    simp [code]
  let raw := code j (e o) v
  obtain ⟨key,p,q⟩ := b
  rw [eq]
  refine ⟨key,p,fun i B x t d => ?_⟩
  apply span_mono _ (q (e i) _ _ t d)
  rintro _ ⟨k,a,rfl⟩
  obtain ⟨k,rfl⟩ := e.surjective k
  exact ⟨k,a,rfl⟩

end NR15.Flag.Ordered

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
  {f : Fin w.length → N → F} {l : Index embed w → Finset L}

theorem ranked_ledger (e : ∀ i, i ∈ kept embed w)
    (a : Ranked F (applyAt Q) (code j none (extra 0 (f ∘ Subtype.val))) (extra ∅ l)
      (aboveRank (rank embed w))) :
    Ranked F (applyAt Q) (code j none (extra 0 f)) (extra ∅ (l ∘ sequence e)) (place w.length) := by
  have h := a.reindex (Equiv.optionCongr (sequence e)) (o:=none) rfl
  have t : extra 0 (f ∘ Subtype.val) ∘ Equiv.optionCongr (sequence e) = extra 0 f := by
    funext i; cases i <;> rfl
  have g : extra ∅ l ∘ Equiv.optionCongr (sequence e) = extra ∅ (l ∘ sequence e) := by
    funext i; cases i <;> rfl
  rwa [place_sequence,t,g] at h

end NR15.Flag.Ordered.TF
