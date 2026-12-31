import Rank2.OnlineBatch.Couple
import Rank2.OnlineBatch.Guide

/-! The first pair of updates pays for computing the new set of
line coordinates. This lower bound holds on all source executions,
including when all columns are inactive. -/
set_option autoImplicit false
namespace Rank2.Online
open Large Listing
variable {I J : Type} {A B C D : Wire} {α β γ : Type} {s m n c d k q : ℕ}
    [Fintype I] [Address I] [Listing I] [DecidableEq I]

theorem Toll.couple {p : Flow A B α} {r : Flow C D β}
    (h : Toll p m) (t : Toll r n) (f : α → β → γ) :
    Toll (Flow.couple p r f) (m+n) := by
  unfold Flow.couple
  exact Toll.bind (Toll.left h C) (fun i => Toll.map (Toll.right t B) (f i))

namespace Batch
open Residual
theorem augment_price {g : MM.Product I (Line m) (Fin s)}
    (e : EC g c 0) (X Y : Finset (Line m)) (Z : Finset I) :
    Toll (Residual.augment g X Y Z) (Fintype.card (Line m)) := by
  rw [Residual.augment,PutMask.difference,Flow.collectAll]
  refine Toll.weaken (Toll.bind (n:=0)
    (Toll.runOn (Toll.gather _ _) (AtLeast.none _)) ?_) (by rw [length_ordered,Finset.card_univ];omega)
  intro l
  let t := e.mono (Nat.le_add_right c (2*fee I+fee (Line m)+64)) le_rfl
  let w := offerList t l Z (by omega)
  intro K _ _ h x
  exact EF'.passes w h x

end Batch
end Rank2.Online
