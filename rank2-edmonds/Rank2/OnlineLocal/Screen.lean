import Rank2.OnlineLocal.ProbeBatch
import Rank2.OnlineLocal.SeatLinks
import Rank2.Internal.PermitLook

/-! Screening a candidate layout against the archived column tree.
The charged pair list is traversed only up to the first witness. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal.LensRun
open Online Local Local.Lens Assign Keys.Tree.Permit
variable {m q c a : ℕ} {p : Exclude m}

def seekCost (m c a : ℕ) := c+a+toll m+512

def lookExtra (m q : ℕ) := 2*toll m+2*price q+toll q+192

@[macro_inline] def compareSlot (s : Seats m q) (f : ∀ i, EC (p i) c a)
    (t : Peers m q) (u : Pos s) :
    EF (once (tree m) (fun e => Code.seq (.seq .snd .fst) (p e))
      (Square.equiv m (Layout.Seat.source s.spec u)) (Square.equiv m (relate s t u))
      (.atIdx (.seq .arg .fst) u.val) (.seq (.seq .arg .snd) .snd) (A:=View m q))
        (seekCost m c a) (lookExtra m q) := by
  let L := origin s u
  let R := otherEnd s t u
  let g (e : Line m) : EC (Code.seq (Code.seq .snd .fst : Code (View m q) _) (p e))
      (seekCost m c a) (3+a+1) :=
    EC.seq (.seq .snd .fst) ((f e).mono (by unfold seekCost;omega) le_rfl)
  let x := Block.onceAt g (number m L.val) (number m R.val)
    (v:=.atIdx (.seq .arg .fst) u.val) (r:=.seq (.seq .arg .snd) .snd)
    (a:=0) (b:=5) (EC.atIdx (.seq .arg .fst) _ (by unfold seekCost;omega))
    (.seq (.seq .arg .snd) .snd) (by unfold seekCost toll;omega)
  let z := EF'.charge L (origin_cost s u) (EF'.charge R (otherEnd_cost s t u) x)
  refine z.relabel ?_ |>.pad (by unfold lookExtra toll;omega)
  rw [show L.val = _ from origin_val s u, show R.val = _ from otherEnd_val s t u]
  rfl

def scanCost (m q c a : ℕ) := seekCost m c a + lookExtra m q+2 + linksFee m q

end Rank2.OnlineLocal.LensRun
