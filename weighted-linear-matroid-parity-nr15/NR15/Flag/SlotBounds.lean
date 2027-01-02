import NR15.Flag.SlotMatching
import NR15.Flag.PaleBatchCost

/-! The total ledger width and the active (black plus one) width
are bounded by the corresponding physical dimensions. -/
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


open NR53.Phys.Bands
variable {x : Cabinet F} {g t : ℕ} {j : Fin N}





variable {y : Publication F N L} {d : Ledger F N L}
  {q₀ : Tagged F (Fin N) L}


variable {a : d.Slot → Fin N} (h₀ : Ledger.Matching i d a)
  (v : AtCell x y s g i d)
  (white : ∀ i : Fin N, Level.count x ≤ i.val → s i = -1)
  {S : Finset (Fin N)} (sub : ∀ j, j ∈ Level.cell x g i → j ∈ S)

include v h₀ in
theorem AtCell.spots (l : d.Slot) : a l ∈ Level.cell x g i := by
  cases l with
  | none => rw [h₀.pivot]; exact v.resident
  | some l => exact v.zone _ _ (h₀.nonzero l)

include v sub
theorem AtCell.width : d.n + 1 ≤ #S := by
  obtain ⟨a,h⟩ := v.valid.matching
  have b : #(univ : Finset d.Slot) ≤ #S :=
    card_le_card_of_injOn a (fun l _ => sub _ (v.spots h l)) h.inj.injOn
  simpa [Ledger.Slot] using b

open NR15.Tier
include white
theorem AtCell.active : #(Pale.Counter.visible d) ≤ #(Fold.black x S) + 1 := by
  obtain ⟨a,h⟩ := v.valid.matching
  unfold Pale.Counter.visible
  apply card_image_le.trans
  refine le_trans (b:=#(insert i (Fold.black x S))) ?_ (card_insert_le _ _)
  apply card_le_card_of_injOn a _ h.inj.injOn
  rintro (_|l) m
  · exact mem_insert.mpr (.inl h.pivot)
  apply mem_insert.mpr; right
  refine mem_filter.mpr ⟨sub _ (v.spots h _),?_⟩
  by_contra! n
  have e : d.tint l = 1 := (mem_filter.mp m).2.resolve_left (Option.some_ne_none _)
  have y := v.valid.hues l _ (h.nonzero l)
  rw [white _ n,e] at y
  norm_num at y

theorem AtCell.marked {V : Pale.Batch.Input F}
    (st : Bundle.Stores d (Pale.Batch.handle V).1) :
    Pale.Batch.widthOf V ≤ #(Fold.black x S) + 1 := by
  have b := (Pale.Counter.names (Pale.Batch.handle V)).2
  rw [Pale.Counter.listed st] at b
  exact b.trans_le (v.active white sub)

end NR15.Flag.Ordered

