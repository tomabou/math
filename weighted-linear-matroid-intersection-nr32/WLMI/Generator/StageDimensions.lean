import WLMI.Generator.StageSizes

/-! # A generator for every shape, including zero rows and zero columns -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option linter.dupNamespace false
namespace WLMI.Setup
open Twin (Tree Draw tree)
open Model

open Twin (draw world World)
open LV WLMI.Uniform Epilogue Skin.Final Border Flag.Tiers
variable {C E : Zone} {r n t d a b l m : C → ℕ}

def meanCost (R : Resources) := meanFactor R + Tall.amount R.q + 600
def worstCost (R : Resources) := worstFactor R + 8*Tall.amount R.q + 600

namespace Request
variable (g : Request C r n) {R : Resources} (e : Equipped R)
include g

theorem empty (R : Resources) (h : ∀ i, r i = 0 ∨ n i = 0) :
    Built R C r n (fun i => budget (meanCost R) (R.exponent+1) (max 1 (n i)) (max 1 (r i)))
      (fun i => worstCost R * max 1 (n i) * (max 1 (r i))^3) := by
  refine Built.typed (fun i => Tall.emptyRun ℚ (r i) (n i))
    ?_ (fun i => Tall.liftZero (h i) (Nat.le_add_left ..) (Nat.le_add_left ..))
    (fun i => .empty (h i))
  generate_from [g.rows,g.cols]

include e
theorem nonempty (hr : ∀ i, 1 ≤ r i) (hn : ∀ i, 1 ≤ n i) :
    Built R C r n (fun i => budget (meanCost R) (R.exponent+1) (max 1 (n i)) (max 1 (r i)))
      (fun i => worstCost R * max 1 (n i) * (max 1 (r i))^3) := by
  simp only [max_eq_right (hr _),max_eq_right (hn _)]
  let p := fun i => r i ≤ n i
  apply Built.split (g.rows.le g.cols)
  · exact ((g.pick p).positive e (fun i => hr i.val) (fun i => i.property)).enlarge
      (fun i => more (hr i.val) ((Nat.le_add_right ..).trans (Nat.le_add_right ..)) (Nat.le_succ _))
      (fun i => Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        ((Nat.le_add_right ..).trans (Nat.le_add_right ..))))
  · exact ((g.pick fun i => ¬p i).tall e (fun i => hn i.val) (fun i => lt_of_not_ge i.property)).enlarge
      (fun i => more (hr i.val) (Nat.le_add_right ..) le_rfl)
      (fun i => Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_add_right ..)))

theorem all :
    Built R C r n (fun i => budget (meanCost R) (R.exponent+1) (max 1 (n i)) (max 1 (r i)))
      (fun i => worstCost R * max 1 (n i) * (max 1 (r i))^3) := by
  let p := fun i => r i = 0 ∨ n i = 0
  apply Built.split ((g.rows.eq (.const 0)).or (g.cols.eq (.const 0)))
  · exact (g.pick p).empty R (fun i => i.property)
  · exact (g.pick fun i => ¬p i).nonempty e
      (fun i => Nat.pos_of_ne_zero fun z => i.property (.inl z))
      (fun i => Nat.pos_of_ne_zero fun z => i.property (.inr z))

end Request

end WLMI.Setup
