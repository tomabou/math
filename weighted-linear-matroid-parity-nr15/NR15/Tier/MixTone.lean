import NR15.Tier.MixMetadata
/-! Hybrid columns live at their uncompressed physical addresses.
Dark and pale columns stay monochromatic during both kinds of
basis changes. -/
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


def updated (k : Fin b.n) := if b.on α β k then b.a.d.entire α β k else b.raw k

theorem updated_small {i : b.J} (h : b.a.Small i) (y : b.Y α β i) :
    b.updated α β (b.slot α β i y) = b.a.d.v α β i y :=
  (ite_eq_left ((b.on_slot α β i y).mpr h)).trans (b.a.d.is_slot α β i y)

theorem updated_big {i : b.J} (g : b.Big i) (y : b.Y α β i) :
    b.updated α β (b.slot α β i y) = b.raw (b.slot α β i y) :=
  ite_eq_right (mt (b.on_slot α β i y).mp g)

theorem realize (u : b.Plain α β) (h : b.present α β u) :
    b.updated α β (b.ref α β u) = b.vectors α β u := by
  rcases u with ((k|i)|⟨i,y⟩)
  · have t := b.a.d.private_axis k h
    exact (ite_eq_right (Bool.eq_false_iff.mp (b.off_unit α β k t))).trans
      (b.shown.raw _ (b.raw_unit k t)).1
  · change b.updated α β (b.slot α β i (b.o α β i)) = axis F (pivot i)
    by_cases g : b.Big i
    · rw [b.updated_big α β g,slot,b.big_o α β g]
      exact (b.shown.raw _ (b.raw_pivot i)).1
    rw [b.updated_small α β (not_not.mp g),o,dite_eq_right g]
    exact b.a.d.empty_vector α β i _ ((b.a.d.label_blank α β _ _).mpr rfl)
  change b.updated α β (b.slot α β i y) = b.vector α β i y
  by_cases g : b.Big i
  · exact (b.updated_big α β g y).trans (b.big_v α β g y h).symm
  rw [b.updated_small α β (not_not.mp g),vector,dite_eq_right g]

theorem ink_mono (u : b.Plain α β) :
    MonoRow (Tags.tint (warehouse b.a.d.x)) (b.ink α β u) (b.vectors α β u) := by
  rcases u with ((k|i)|⟨i,y⟩)
  · exact Row.monochrome b.valid (.inl (.inl k))
  · change MonoRow _ (b.shade α β (b.slot α β i (b.o α β i))) (axis F (pivot i))
    by_cases g : b.Big i
    · rw [b.off_shade α β _ (mt (b.on_slot α β i _).mp g),slot,b.big_o α β g]
      exact Row.monochrome b.valid (.inl (.inr i))
    have t := b.a.d.mono α β (b.slot α β i (b.o α β i))
    have m := b.realize α β (.inl (.inr i)) trivial
    change b.updated α β (b.slot α β i (b.o α β i)) = axis F (pivot i) at m
    rw [updated,ite_eq_left ((b.on_slot α β i _).mpr (not_not.mp g))] at m
    rw [m] at t
    rw [b.on_shade α β ((b.on_slot α β i _).mpr (not_not.mp g))]
    exact t
  change MonoRow _ (b.shade α β (b.slot α β i y)) (b.vector α β i y)
  by_cases g : b.Big i
  · rw [b.off_shade α β _ (mt (b.on_slot α β i _).mp g),slot,vector,dite_eq_left g,
      Function.comp_apply,← switched α β g y]
    cases switch α β g y with
    | none => exact fun _ h => (h rfl).elim
    | some j =>
      rw [oldSlot,b.shown.color i g]
      exact Row.monochrome b.valid (.inr ⟨i,some j⟩)
  rw [b.on_shade α β ((b.on_slot α β i _).mpr (not_not.mp g)),vector,dite_eq_right g]
  have h := b.a.d.mono α β (b.a.d.slot α β i y)
  rw [b.a.d.is_slot] at h
  exact h

theorem graded : Graded (b.matrix α β) (b.ink α β) Bool.not := by
  intro i j e
  have t := (b.ink_mono α β j).through (D:=trimmed b.a.d.D (warehouse b.a.d.x).1.1.2)
    (tint_grade b.a.d.c) (fun q => Bool.not_not q)
  have u := (b.ink_mono α β i).cross t e
  simp [u]

theorem alt : Alt (b.matrix α β) :=
  (matrixForm (trimmed b.a.d.D (warehouse b.a.d.x).1.1.2).form).table_alt (b.vectors α β)

end Hybrid
end NR15.Tier.Market
