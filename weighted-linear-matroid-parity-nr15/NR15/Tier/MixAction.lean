import NR15.Tier.MixPassage
/-! Local multiplication agrees with the sparse transformed column
for every nonblank slot. -/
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

variable {R D : ℕ} {dark : Bool} {G : Grid F}


theorem mass_at (i : b.J) :
    rows (Passage.x (b.pass α β R D dark G) (key i)) = b.mass i := by
  rw [b.x_at]
  rfl

theorem compact {i : b.J} (h : b.a.Small i) :
    let a := b.pass α β R D dark G
    Compact (Passage.x a (key i)) (Passage.s a (key i)) (2*pairs (Passage.x a (key i))) := by
  dsimp only
  rw [b.width_at,b.x_at,b.s_at α β h]
  exact (b.a.d.result α β i).compact

theorem small_zero {i : b.J} (h : b.a.Small i) (y : b.Y α β i) :
    b.rank α β i y = 0 ↔ b.a.d.labels α β i y = ∅ := by
  rw [b.small_card α β h,labels,dite_eq_right (show ¬b.Big i from fun e => e h),card_eq_zero]

theorem actual {i : b.J} (h : b.a.Small i) (y : b.Y α β i)
    (p : dark = true → b.shade α β (b.slot α β i y) = true)
    (z : b.rank α β i y ≠ 0) {j : ℕ} (t : j < D) :
    let a := b.pass α β R D dark G
    let c := Passage.item a (key i)
    c.2 j (c.1 y.val) = ∑ k : Fin b.n, G j k.val * b.a.d.v α β i y k := by
  let a := b.pass α β R D dark G
  have lh : rows (Passage.x a (key i)) ≤ (Passage.scene a).1.2 :=
    (b.mass_at α β i).trans_le h
  have u : y.val < 2*pairs (Passage.x a (key i)) :=
    y.isLt.trans_eq (b.width_at α β i).symm
  have r := Passage.act a lh (b.compact α β h) t u ((b.flagged_slot α β i y).mpr p)
  refine r.trans ?_
  change (∑ k : Axis (Passage.x (b.pass α β R D dark G) (key i)),
    G j (axisAt _ (number _ k).val) * query _ (Passage.s a (key i)) y.val (spot _ k)) = _
  dsimp only [a]
  rw [b.x_at,b.s_at α β h]
  change (∑ k : Axis (b.a.d.box i), G j (axisAt (b.a.d.box i) (number _ k).val) *
    query (b.a.d.box i) (b.a.d.data α β i) y.val (spot (b.a.d.box i) k)) = _
  apply Fintype.sum_of_injective _ (b.a.d.lift i).injective
  · intro k c
    rw [b.a.d.lift_zero α β i y k (mt ((b.a.d.part i).axis k).mpr c),mul_zero]
  intro l
  have w : (slips (b.a.d.data α β i) y.val).1.1 ≠ 0 :=
    mt ((b.a.d.read_blank α β i y).trans (b.small_zero α β h y).symm).mp z
  have e : b.a.d.localVector α β i y l =
      query (b.a.d.box i) (b.a.d.data α β i) y.val (spot (b.a.d.box i) l) := ite_eq_right w
  rw [b.a.d.lift_value,e]
  exact congrArg₂ (· * ·) (congrArg (G j) ((b.a.d.localize i).site.address l)) rfl

end Hybrid
end NR15.Tier.Market
