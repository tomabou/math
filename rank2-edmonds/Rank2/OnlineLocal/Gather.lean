import Rank2.OnlineLocal.SeatPacket
import Rank2.Reduce.Gather

/-! Gather a padded submatrix by direct sparse slot reads. The
two row/column lookups and the tests for vacancies are explicit. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal.Assign
open Online Local
variable {m q c a : ℕ} {W : Wire} {I J : Type}
  [Fintype I] [Address I] [Fintype J] [Address J]

@[macro_inline] def entry {p : Code W (Mat I J)} (e : EC p c a) (hc : a+1 ≤ c)
    (i : I) (j : J) : EC (Code.get p i j) c 0 :=
  (e.atIdx i hc).atIdx j (by omega)

@[macro_inline] def gatherCore {p : Code W (Mat (Line m) (Line m))} (s : Seats m q)
    (e : EC p c a) (hc : 2*price q+128+a ≤ c) : EC (Layout.readCore s.spec p) c 4 := by
  unfold Layout.readCore Code.matrix
  refine EC.tab (a:=4) (fun i => EC.tab (a:=0+(price q+20)+1+(price q+20)+1)
    (fun j => ?_) ?_) ?_
  · dsimp only
    rw [← s.get_val,← s.get_val]
    refine EC.charge _ (s.get_cost i.1) (EC.charge _ (s.get_cost j.1) ?_)
    split
    · exact entry e (by omega) _ _
    exact EC.lit false (by omega)
  all_goals rw [show Listing.fee (Line q) = 3 from rfl]; omega

@[macro_inline] def gatherRight [Listing J] {p : Code W (Mat (Line m) J)}
    (s : Seats m q) (e : EC p c a) (hc : price q + Listing.fee J + 128 + a ≤ c) :
    EC (Layout.readRight s.spec p) c 4 := by
  unfold Layout.readRight Code.matrix
  refine EC.tab (a:=Listing.fee J+1) (fun i => EC.tab (a:=0+(price q+20)+1)
    (fun j => ?_) ?_) ?_
  · dsimp only
    rw [← s.get_val]
    refine EC.charge _ (s.get_cost i.1) ?_
    split
    · exact entry e (by omega) _ _
    exact EC.lit false (by omega)
  · omega
  · rw [show Listing.fee (Line q) = 3 from rfl]; omega

@[macro_inline] def gatherRow {p : Code W (Table (Line m) Scalar)}
    (s : Seats m q) (e : EC p c a) (hc : price q+128+a ≤ c) :
    EC (Layout.readRow s.spec p) c 4 := by
  unfold Layout.readRow
  refine EC.tab (a:=0+(price q+20)+1) (fun i => ?_) ?_
  · rw [← s.get_val]
    refine EC.charge _ (s.get_cost i.1) ?_
    split
    · exact e.atIdx _ (by omega)
    exact EC.lit false (by omega)
  · rw [show Listing.fee (Line q) = 3 from rfl]; omega

end Rank2.OnlineLocal.Assign
