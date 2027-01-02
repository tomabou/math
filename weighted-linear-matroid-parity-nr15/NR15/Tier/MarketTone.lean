import NR15.Tier.MarketPlain
/-! Extend the observed colours to the full formal table. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Market
open NR53 NR53.Phys NR53.Wedge NR53.Wedge.Recover NR53.Branched
open NR53.Front Finset Matrix NR53.Skew NR53.Skew.Hubs Classical
open NR15.Root.Tags NR15.Tier.Deal NR15.Digit
open NR15.Tier.Wire.Reader (Image run cabinet)
variable {F : Type} [Field F] [DecidableEq F] {σ : ℝ}
namespace Desk
variable (d : Desk F) (α : Passes F σ) (β : SignedTerminal.Solver α)

def tone : d.Plain α β → Bool
  | .inl (.inl k) => NR15.Root.Tags.tint (warehouse d.x) k
  | u => d.color α β u

theorem tone_eq (u : d.Plain α β) (h : d.present α β u) :
    d.tone α β u = d.color α β u := by
  rcases u with ((k|i)|⟨i,y⟩)
  · refine d.mono α β k k ?_
    rw [d.is_unit α β k (d.private_axis k h)]
    simp [axis]
  · rfl
  rfl

theorem tone_mono (u : d.Plain α β) :
    MonoRow (NR15.Root.Tags.tint (warehouse d.x)) (d.tone α β u) (d.vectors α β u) := by
  rcases u with ((k|i)|⟨i,y⟩)
  · intro j h
    change axis F k j ≠ 0 at h
    by_cases t : j = k
    · subst j; rfl
    exact (h (by simp [axis,t])).elim
  · rw [← d.realize α β (.inl (.inr i)) trivial]
    exact d.mono α β _
  have h := d.mono α β (d.slot α β i y)
  rw [d.is_slot] at h
  exact h

theorem graded : Graded (d.matrix α β) (d.tone α β) Bool.not := by
  intro i j e
  have t := (d.tone_mono α β j).through (D:=trimmed d.D (warehouse d.x).1.1.2)
    (tint_grade d.c) (fun q => Bool.not_not q)
  have u := (d.tone_mono α β i).cross t e
  simp [u]

theorem alt : Alt (d.matrix α β) :=
  (matrixForm (trimmed d.D (warehouse d.x).1.1.2).form).table_alt (d.vectors α β)

theorem tone_bij (u : d.Plain α β) (h : d.present α β u) :
    d.idAt α β u < d.black α β ↔ d.tone α β u = true := by
  rw [d.tone_eq α β _ h]
  exact d.color_bij α β _ h

end Desk
end NR15.Tier.Market
