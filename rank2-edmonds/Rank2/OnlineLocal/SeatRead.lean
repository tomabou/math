import Rank2.OnlineLocal.SeatVisit
import Rank2.OnlineLocal.FuseEnter
import Rank2.Internal.SeatSubmit

/-! The representative may be a vacant slot on an unreachable
branch. The same default is used as in the arithmetic continuation. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal.Assign
open Online Local Local.Layout.Seat Large
variable {m q : ℕ}

def readFee (q : ℕ) := 2*price q+toll q+256

noncomputable def reader (W : Wire) (i r : Line q) (e : Line m) (j : Option (Fin m)) :
    Flow (Both (Flat.Weights q) W) (Both (Flat.Weights q) W) (Ends m) :=
  Flow.test (.isZero (.atIdx .fst i)) (Flow.ret ⟨e,e,false⟩)
    (Flow.test (.le (.number 1) (.number (j.elim 0 fun z => z.val+1)))
      (Flow.ret ⟨e,(j.getD e.1,r.2),true⟩) (Flow.ret ⟨e,e,true⟩))

def evaluate (W : Wire) (i r : Line q) (e : Line m) (j : Option (Fin m)) :
    EF (reader W i r e j) 128 0 := by emit_ef

theorem retrieve_paid (W : Wire) (s : Layout m q) (R : Route q) (u : Position s) :
    EF'.Pays (retrieve (W:=W) s R u) 1 := EF'.Pays.test _ _ _

def readAt (W : Wire) (s : Seats m q) (R : Routing q) (u : Pos s) :
    EF (retrieve (W:=W) s.spec R.spec u) (readFee q) 0 := by
  let a := origin s u
  let r := R.get u.val
  let j := s.get r.val.1
  let f := evaluate W u.val r.val a.val j.val
  let g := EF'.charge a (origin_cost _ _) (EF'.charge r (R.get_cost _)
      (EF'.charge j (s.get_cost _) f))
  let e := g.relabel (q:=retrieve (W:=W) s.spec R.spec u) (by
    simp only [a,r,j,origin_val,R.get_val,s.get_val]
    rfl)
  exact e.transfer (retrieve_paid _ _ _ _) (by unfold readFee;omega)
    (by unfold readFee;rw [Nat.mul_one];omega)

@[macro_inline] def oneRule {I : Type} [Fintype I] [Address I] (s : Records m) (r : Note m) (i : I) :
    EF' (Book.applyOne s.spec (note r) i) Records.spec (Fusion.changeFee m) 12 := by
  let e := Fusion.enter s r
  have h := Fusion.big m
  let f : EC (Code.pair .snd (Code.atIdx .fst i) : Code (Book.Stack m I) (Book.Input m))
      (Fusion.changeFee m) 2 := EC.pair .snd (.atIdx .fst i (by omega))
  exact e.around (g:=fun _ => .pair (.seq .fst .fst) .snd) f
    (fun _ => EC.pair (.seq .fst .fst) .snd)

end Rank2.OnlineLocal.Assign
