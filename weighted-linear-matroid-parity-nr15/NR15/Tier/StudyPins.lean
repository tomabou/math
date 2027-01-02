import NR15.Tier.StudyRead
/-! Every selected tip uses a nonempty label, and no two selected
tips use a common physical element. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Study
open NR53 NR53.Wedge NR53.Wedge.Recover NR53.Skew NR15.Root.Tags
  NR15.Tier.Tree NR15.Flag.Pf.Tag.Setting Finset Module
open NR15.Flag.Ordered NR15.Root.Slots
open scoped Classical
variable {F N H D : Type} [Field F] [Fintype N] [DecidableEq N] [DecidableEq D]
  {Q : H → Tagged F N D} {T : Set H}
  {pay : D → ℤ} {own : H → Set D} {stem : H → N}
  {A : Wedge.Form F (N → F)} {d : Dual F (N → F)}
  {raw : Finset D → N → F}
  [DecidableEq H] [Fintype ↥T] {U : ↥T → Type}
  [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)]
  {group : ∀ i,U i → Finset D} {seed : ∀ i,U i}
  {v : ∀ i,U i → N → F} {r : ∀ i,U i → ℕ}
  (child : ∀ i, Box (Q i.val) (stem i.val) (seed i) (v i) (group i) (r i))
  (sound : Sound Q T stem) (acct : Account Q T pay own)

open NR15.Root.Flag (Sequence Highest Realizes)
open NR15.Root.DNS.Spine (Stars)
variable [DecidableEq F] [Fintype H] [Fintype D]
  {I : Type} [Fintype I] [DecidableEq I]
  {h : I → I} {tip : All seed → I} {L : I → N → F}
  {ρ ι : I → ℕ} {w : Sequence I F} {lookup : I → Finset D}
  (atlas : TF.Atlas (owner seed) h tip stem (vector seed v) L)
  (paid : ∀ i, ρ (tip i) = priority seed r i)
  (blank : ∀ i, lookup (h (tip i)) = ∅)
  (read : ∀ i, lookup (tip i) = group i.1 i.2.val)

include child acct atlas blank read

theorem pins_size (a : ∀ i,U i) :
    let S := TF.pins h tip (select seed a)
    #S ≤ 2 * #(S.biUnion lookup) := by
  intro S
  let m := (select seed a).val
  have t : #S ≤ 2 * #m := by
    refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _ ∈ m, 2 := sum_le_sum fun i _ => by
        simpa using card_insert_le (h (tip i)) ({tip i} : Finset I)
      _ = _ := by simp [Nat.mul_comm]
  refine t.trans (Nat.mul_le_mul_left 2 ?_)
  rw [card_biUnion (distinct child acct blank read)]
  have u : m.image tip ⊆ S := by
    intro i e
    obtain ⟨k,y,rfl⟩ := mem_image.mp e
    exact (atlas.selected _).mpr y
  calc
    #m = ∑ _ ∈ m.image tip, 1 := by simp [card_image_of_injective _ atlas.one]
    _ ≤ ∑ i ∈ m.image tip, #(lookup i) := by
      apply sum_le_sum
      intro i e
      obtain ⟨k,_,rfl⟩ := mem_image.mp e
      rw [read]
      exact Nat.one_le_iff_ne_zero.mpr (fun h =>
        k.2.prop (((child k.1).clear _).mp (card_eq_zero.mp h)))
    _ ≤ _ := sum_le_sum_of_subset u

end NR15.Tier.Study
