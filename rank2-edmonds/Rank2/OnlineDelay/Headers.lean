import Rank2.OnlineDelay.Fees
import Rank2.OnlineBristle.Strip
import Rank2.Forest.Partners
import Rank2.Forest.Services

/-! Concrete size bounds where the delayed service is invoked. -/
set_option autoImplicit false
namespace Rank2.OnlineDelay
open Forest Forest.Epoch UniformForest UniformForest.Queue OnlineBristle

variable {m n p a s : ℕ} {Y : Memory m p}

/-- A real component always contains its root, so the charge in
`partIndexed` includes the entire column range at every call from `strip`. -/
theorem strip_axes (v : Layout Y) (j : Ref Y)
    (R : Vector (Thin.Choice (Line m)) m) :
    indexSize (Line (v.road j).size) (Line (viewAt R j).1) =
      (v.road j).size*2 + (viewAt R j).1*2 := by
  have h := Y.forest.tree_pos j.idx
  have hv := (v.fits j).card
  simp only [indexSize,line_size]
  rw [ite_eq_right (by omega)]

/-- The fixed shape certificate accounts even for the right header
of a panel with zero rows. The term on the left includes the finite
dictionaries of all the subprocedures, also those beyond a failed test. -/
theorem design_axes (j : Design m n p) (a s : ℕ) :
    256*((n+p+2*m+2*s+2*a+1) + 2*(2*s+1) + (n+2*s+1) +
      (2*m+2*s+1) + (p+2*s+1)) ≤ setupFee (preload m n s a) :=
  axes j.right

end Rank2.OnlineDelay

