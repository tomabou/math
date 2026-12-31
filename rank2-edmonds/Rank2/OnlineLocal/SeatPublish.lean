import Rank2.OnlineLocal.SeatRead
import Rank2.OnlineLocal.Offset
import Rank2.Reduce.Record

/-! Consume the local list of equations one at a time, maintaining
the sparse page and its numeric weights. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal.Assign
open Online Local Local.Layout.Seat Large
variable {m q : ℕ}

def issueFee (m q : ℕ) := readFee q + Fusion.changeFee m + 32

theorem submit_paid (s : Layout m q) (L : Route q) (t : History.Handle m)
    (u : Position s) (a : History.Cover m) :
    EF'.Pays ((retrieve (W:=Local.File m) s L u).bind
      fun e => Book.applyOne a ⟨e,t⟩ u.val) 1 :=
  ((Online.Must.start _ _).bind _).pays

def send (s : Seats m q) (R : Routing q) (t : Slip m) :
    (l : List (Pos s)) → (a : Records m) →
      EF' (submit s.spec R.spec t.spec l a.spec) Records.spec (issueFee m q) 1
  | [],a => EF'.ret a
  | u::l,a =>
    let d := readFee q + Fusion.changeFee m
    let r := (readAt (Local.File m) s R u).mono (d:=d) (Nat.le_add_right ..) le_rfl
    let e := r.bind (out:=Records.spec)
      (f:=fun x => Book.applyOne a.spec ⟨x,t.spec⟩ u.val)
      (fun x => (oneRule a ⟨x,t⟩ u.val).mono (d:=d) (Nat.le_add_left ..) le_rfl)
    e.next (f:=submit s.spec R.spec t.spec l) (out:=Records.spec)
      (fun b => send s R t l b)
      (submit_paid s.spec R.spec t.spec u a.spec) (by unfold issueFee;dsimp [d];omega)

def publishFee (m q : ℕ) := issueFee m q + fee m q + 4

def publish (s : Seats m q) (R : Routing q) (t : Slip m) (a : Records m) :
    EF' (Layout.publish s.spec R.spec t.spec a.spec) Records.spec (publishFee m q) 10 := by
  let f := (visitList (Layout.Submit m q) s).mono (d:=publishFee m q)
    (by unfold publishFee;omega) le_rfl
  refine f.bind (b:=4) (out:=Records.spec)
    (f:=fun l => (submit s.spec R.spec t.spec l a.spec).bind fun y => Flow.exec .snd y)
    fun l => ?_
  let e := (send s R t l a).mono (d:=publishFee m q) (by unfold publishFee;omega) le_rfl
  exact e.afterBy (f:=fun _ => .snd) (fun _ => EC.snd)

end Rank2.OnlineLocal.Assign
