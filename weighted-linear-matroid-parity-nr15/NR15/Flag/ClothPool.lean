import NR15.Flag.ClothBands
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


open Bundle NR15.Tier
variable {b : Bundle.Packet} (stored : Stores d b)
include v stored white sub

theorem AtCell.pool (c : Bool) :
    #(Bundle.pool b c) ≤ #(Bottom.shade x S c) := by
  obtain ⟨a,h⟩ := v.valid.matching
  let K := (range (Bundle.count b)).filter (wanted b c)
  let I (r : K) : Fin d.n := ⟨r.val,(mem_range.mp (mem_filter.mp r.prop).1).trans_eq stored.len⟩
  let w : K → Fin N := fun r => a (some (I r))
  have inj : Function.Injective w := by
    intro r t e
    have g : I r = I t := Option.some.inj (h.inj e)
    exact Subtype.ext (congrArg Fin.val g)
  have yes (r : K) : w r ∈ Bottom.shade x S c := by
    have g := sub _ (v.spots h (some (I r)))
    cases c with
    | false => exact g
    | true =>
      refine mem_filter.mpr ⟨g,?_⟩
      have z : d.tint (I r) = 1 := by
        rw [stored.color,TF.tone,show Bundle.black b (I r).val = true from
          (mem_filter.mp r.prop).2.resolve_left (by decide)]
        rfl
      by_contra! n
      have e := v.valid.hues (I r) _ (h.nonzero (I r))
      rw [white _ n,z] at e
      norm_num at e
  have t : #K ≤ #(Bottom.shade x S c) := by
    rw [← Fintype.card_coe,← card_univ]
    exact card_le_card_of_injOn w (fun r _ => yes r) inj.injOn
  exact card_image_le.trans t

theorem AtCell.small (p : Level.Sound N x) (q : Fold.Slot x) (c : Bool)
    (h : S ⊆ Fold.Body p q) :
    #(Bundle.pool b c) ≤ Aux.Ridge.rows p q c := by
  apply (v.pool white sub stored c).trans
  apply card_le_card
  cases c
  · exact h
  exact filter_subset_filter _ h

end NR15.Flag.Ordered

