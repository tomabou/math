import NR15.Tier.MixFrame
/-! Reindex the unweighted ledgers by the same physical slots
as the small-star calls. A large-star pivot stays fixed. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Market
open NR53 NR53.Phys NR53.Wedge NR53.Wedge.Recover NR53.Branched
open NR53.Front Finset Matrix NR53.Skew NR53.Skew.Hubs Classical
open NR15.Root.Tags NR15.Tier.Deal NR15.Digit
open NR15.Tier.Wire.Reader (Image run cabinet)
variable {F : Type} [Field F] [DecidableEq F] {σ : ℝ}
open NR15.Flag.Ordered NR15.Root
namespace Hybrid
variable (b : Hybrid F) (α : Passes F σ) (β : SignedTerminal.Solver α)


abbrev J := b.a.J
abbrev n := b.a.n
abbrev Y := b.a.d.Y α β
def Big (i : b.J) := ¬b.a.Small i

def oldSlot (i : b.J) : (b.old i).Slot → Fin b.n
  | none => pivot i
  | some j => b.θ i j

variable {b} {i : b.J} (g : b.Big i)
include g
theorem old_inj : Function.Injective (b.oldSlot i) := by
  rintro (_|j) (_|k) e
  · rfl
  · exact ((b.shown.own i g k).2 e.symm).elim
  · exact ((b.shown.own i g j).2 e).elim
  exact congrArg some (b.shown.bij i g e)

theorem old_range (k : Fin b.n) : k ∈ Set.range (b.oldSlot i) ↔ b.a.d.R.ofAxis k = i.val := by
  constructor
  · rintro ⟨(_|j),rfl⟩
    · exact b.a.d.R.own i.val
    exact (b.shown.own i g j).1
  intro h
  by_cases m : k = pivot i
  · exact ⟨none,m.symm⟩
  obtain ⟨a,rfl⟩ := b.shown.cover i g k h m
  exact ⟨some a,rfl⟩

theorem equal_range : Set.range (b.a.d.slot α β i) = Set.range (b.oldSlot i) := by
  ext k
  exact (b.a.d.slots α β i k).trans (old_range g k).symm

def switch (g : b.Big i) : b.Y α β i ≃ (b.old i).Slot :=
  ((Equiv.ofInjective _ (b.a.d.slot_inj α β i)).trans
    (Equiv.subtypeEquivRight (fun x => iff_of_eq (congrFun (equal_range α β g) x)))).trans (Equiv.ofInjective _ (old_inj g)).symm

theorem switched (y : b.Y α β i) :
    b.oldSlot i (switch α β g y) = b.a.d.slot α β i y :=
  congrArg Subtype.val ((Equiv.ofInjective _ (old_inj g)).apply_symm_apply
    (Equiv.subtypeEquivRight (fun x => iff_of_eq (congrFun (equal_range α β g) x)) (Equiv.ofInjective _ (b.a.d.slot_inj α β i) y)))

end Hybrid
end NR15.Tier.Market

