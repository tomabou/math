import NR15.Flag.LaneSchedule
import NR15.Flag.MarkSpot

/-! Local certificate for each transported target. The same
certificate handles every scale of an ordered hit and every
ticket for a price or pivot hit. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Lane
open NR53 NR15.Run Roster Finset
variable {F : Type} [Field F] [DecidableEq F]
    {m n i j k l t a b L : ℕ}


structure Visible (z : Meta F) (i : ℕ) (x y : Marks.Spot) (cost : ℕ) : Prop where
  order : ∀ L, 0 < L → ∀ g : Prop, (g → orderHit z L i) → Marks.moves x y L cost g
  price : ∀ j, ∀ g : Prop, (g → priceHit z j i) → Marks.paid x y cost g
  pivot : ∀ g : Prop, (g → rangeHit z i) → Marks.paid x y cost g

namespace Visible
variable {z : Meta F} {x y : Marks.Spot} {g : Prop}
  (c : Visible z i x y k)
include c

theorem ord (u : 0 < L) (h : g → (event z 0 L t i).1) :
    Marks.moves x y L k g :=
  c.order L u g (fun a => of_decide_eq_true (show decide (orderHit z L i) from h a))

theorem fee (d : m ≠ 0) (h : g → (event z m L t i).1) : Marks.paid x y k g := by
  by_cases e : m = 1
  · apply c.pivot
    intro u
    simpa [event,e,pivotEvent] using h u
  apply c.price (m-2)
  intro u
  simpa [event,e,d,priceEvent] using h u

end Visible

end NR15.Flag.Lane
