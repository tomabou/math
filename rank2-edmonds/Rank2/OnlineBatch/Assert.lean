import Rank2.OnlineBatch.Sets
import Rank2.Large.ClaimLists

/-! Merge two partial colors with a class in both neighboring cuts.
All five sparse masks are materialized and the result is collected
by an ordered pass without a duplicate check. -/
set_option autoImplicit false
namespace Rank2.Online.Batch
open Large Large.Batch.ClaimIndex Listing
variable {m c : ℕ} {W : Wire}

@[noinline, nospecialize] def gatherMask (u : Masks (Line m))
    (hc : 16 ≤ c := by decide) :
    EF (select (A:=W) u) c 46 := by
  have hl : fee (Line m)=3 := rfl
  refine EF'.runOn (a:=6) (b:=34) ?_ ?_
  · exact EF.collectSet (a:=0) (fun i => by emit_ec) (by omega)
  exact EC.pair (EC.buildSet u.source (by omega)) (EC.pair (EC.buildSet u.left (by omega))
    (EC.pair (EC.buildSet u.right (by omega)) (EC.pair (EC.buildSet u.mid (by omega))
      (EC.buildSet u.extra (by omega)))))

end Rank2.Online.Batch
