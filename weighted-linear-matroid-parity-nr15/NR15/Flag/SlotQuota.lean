import NR15.Flag.SlotAssign

/-! The compact plans pay only for the selected color of the side
children, and for the retained child's own pivot. -/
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
  {m : ℕ}
  {z : Layer R p s h P} {q : z.Tops → Tagged F (Fin N) (Fin m)}
  {k : H} {T : Set H} {i : Fin N}


open NR15.Root Submodule
variable {K : Type} {τ : Reprice.Task K N}
    {A : Matrix (Fin N) (Fin N) F} {f : (Fin m) → K} {pay : (Fin m) → ℤ}
    {Q : H → Tagged F (Fin N) (Fin m)}


open NR53.Phys.Bands
variable {x : Cabinet F} {g t : ℕ} {j : Fin N}



open NR53.Packing NR15.Tier NR15.Run
variable [DecidableEq F] {M : Fold.Panel F} {y : Publication F N (Fin m)}
    {d : Ledger F N (Fin m)} (r : Profile M x τ f)



variable {a : Fold.Slot x} {b₀ : Level.Sound N x}
open NR15.Tier

namespace Bottom
variable (c : Bottom r.sound a A τ f pay y T z q k)
    {b l : ↥(TF.Children z k)} {a' : Fold.Slot x}


variable [Fintype U] {C : ↥(TF.Children z k) → Ledger F N (Fin m)}
    (children : ∀ l, AtCell x y s (Fold.bot a + 1) (z.hubs.hub l.val) (C l))
    (best : Best r.sound a z k b)
    (white : ∀ i : Fin N, Level.count x ≤ i.val → s i = -1)

variable {v : TF.Cells C → Fin N} (g₀ : Assignment C v)
open TF.Linked NR15.Root.Loom NR15.Root.DNS.Spine


def shade (x : Cabinet F) (S : Finset (Fin N)) (u : Bool) :=
  if u then Fold.black x S else S

theorem outside (j : TF.Cells C) (e : j ∉ TF.heavyArms C b) :
    j.1 ≠ b ∨ j = TF.hubCell C b := by
  rcases j with ⟨l,j⟩
  by_cases h : l = b
  · subst l
    cases j with
    | none => exact .inr rfl
    | some j => exact (e (mem_image.mpr ⟨j,mem_univ _,rfl⟩)).elim
  exact .inl h

include r c g₀ white
theorem Assignment.dark_count :
    #(dark (TF.charcoal C) univ) ≤ #(Fold.black x (Fold.Core r.sound a)) := by
  apply card_le_card_of_injOn v _ g₀.inj.injOn
  intro j m
  exact mem_filter.mpr ⟨g₀.inside r c _,g₀.black r c white j (mem_filter.mp m).2⟩

include best
theorem Assignment.tickets (u : Bool) :
    TF.Linked.tickets (TF.charcoal C) (TF.heavyArms C b) u ≤
      #(shade x (Fold.Light r.sound a) u) + 1 := by
  let A := keptInputs univ (TF.charcoal C) u
  let S := keptInputs (TF.heavyArms C b) (TF.charcoal C) u
  have s : S ⊆ A := filter_subset_filter _ (subset_univ _)
  change #A - #S ≤ _
  rw [← card_sdiff_of_subset s]
  refine le_trans (b:=#(insert (v (TF.hubCell C b)) (shade x (Fold.Light r.sound a) u)))
    ?_ (card_insert_le _ _)
  apply card_le_card_of_injOn v _ g₀.inj.injOn
  intro j m
  obtain ⟨l,h⟩ := mem_sdiff.mp m
  have e := (mem_filter.mp l).2
  rcases outside j (show j ∉ TF.heavyArms C b from fun t => h (mem_filter.mpr ⟨t,e⟩)) with n|rfl
  · apply mem_insert.mpr; right
    have t := c.side best (g₀.home j) n
    cases u with
    | false => exact t
    | true => exact mem_filter.mpr ⟨t,g₀.black r c white j (e.resolve_left (by decide))⟩
  exact mem_insert_self _ _

theorem Assignment.quota :
    Loom.quota (TF.heavyArms C b) ≤ #(Fold.Light r.sound a) + 1 := by
  have g := g₀.tickets r c best white false
  simpa [TF.Linked.tickets,keptInputs,shade,Loom.quota] using g

theorem Assignment.dark_quota :
    darkQuota (TF.charcoal C) (TF.heavyArms C b) ≤ #(Fold.black x (Fold.Light r.sound a)) + 1 := by
  have g := g₀.tickets r c best white true
  simpa [TF.Linked.tickets,keptInputs,shade,darkQuota,dark] using g

end Bottom
end NR15.Flag.Ordered

