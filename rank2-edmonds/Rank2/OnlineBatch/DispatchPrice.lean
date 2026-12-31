import Rank2.OnlineBatch.LocalCode
import Rank2.Large.Requests

/-! Lower bounds for one dispatch. The address computation pays
for the cardinality pass. Even an inactive branch pays for testing
its flag, independently of the size of the group. -/
set_option autoImplicit false
namespace Rank2.Online.Batch
open Large Listing Bank Site
variable {d m a s k : ℕ} {B T O J : Type} [Fintype B] [Address B] [Listing B]
    [DecidableEq B] [Fintype T] [Address T] [Listing T]
    [Fintype O] [Address O] [Listing O] [Address J] [DecidableEq J]
    {u : LevelKernels d m a s T}

namespace LevelEC

theorem process_price (e : LevelEC u k) (i : Fin m) (G : Finset (Fin m))
    (O I : Type) [Fintype O] [Address O] [Listing O] [Fintype I] [Address I] [Listing I]
    [DecidableEq I] (J : B → Finset (Line m)) :
    Toll (u.process i G O I J) 1 := by
  let r := e.test.review (T:=I) (I:=O) (m:=G.card) e.compact le_rfl
  let v := 2*limit m+3*fee (Line G.card)+fee T+84
  let t := e.compact.broadcast (e.product.mono (Nat.le_add_right k v) le_rfl) u.unit
    G (Line G.card) (Slots.initialized J).val (Nat.zero_lt_of_lt i.isLt)
    (Nat.le_add_left ..)
  have h : Toll (Bank.send u.compact u.product u.unit G (Line G.card)
      (Slots.view id (Slots.initialized J).val)) 0 := t.passes
  rw [Slots.view_initialized] at h
  rw [LevelKernels.process]
  refine @Toll.bind _ _ _ _ _ 1 0 _ _ (Toll.right ?_ _) ?_
  · rw [Large.judge]
    exact Toll.test (Toll.pre r.passes (AtLeast.none _))
      (Toll.exec _ (AtLeast.none _)) (AtLeast.none _)
  rintro (_|j)
  · exact Toll.map h _
  exact Toll.exec _ (AtLeast.none _)

theorem dispatch_price (e : LevelEC u k) (p : Zones (Fin m)) (D : Finset (Fin m))
    (E : Finset (Line m)) (U : Finset J) (O : Type) [Fintype O] [Address O] [Listing O]
    (A : Finset (Line m)) (i : D) (J₀ : B → Finset (Line m)) :
    Toll (Site.dispatch u p D E U O A i J₀) ((p.group i.val).card+1) := by
  rw [Site.dispatch]
  refine Toll.weaken (Toll.withData (e.process_price _ _ _ _ _)
    (AtLeast.pair (AtLeast.none _) (AtLeast.pair
      (AtLeast.seq (AtLeast.none _) (local_price _ _)) (AtLeast.none _)))
    (fun _ => AtLeast.none _)) ?_
  omega

end LevelEC
end Rank2.Online.Batch
