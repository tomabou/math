import Rank2.OnlineLocal.FuseCell
import Rank2.Union.Insert

/-! Merge of two classes. The two representative reads happen
before the tests. The full scan and write happen only when the
merge has selected a disappearing representative. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal.Fusion
open Online Local Local.Flat Local.Fuse Large
variable {m : ℕ}

def fuseCost (m : ℕ) := 2*toll m+256

theorem update_paid (R : Route m) (t : Ends m) (d : Change m) :
    EF'.Pays (Fuse.run R t d) (Fintype.card (Line m)) :=
  (((Online.Must.exec (first_paid R) ()).bind _).bind _).pays

def sweep (R : Routing m) (t : Ends m) (d : Change m) :
    EF' (Fuse.run R.spec t d) Routing.spec (fuseCost m+4) 24 := by
  let l := Listing.make (I:=Line m) ()
  let f := scan R t d (c:=fuseCost m) le_rfl l.val
  let g := first R (c:=fuseCost m) (by unfold fuseCost;omega)
  let a := (f.beforeBy g).afterBy (f:=fun _ => .seq .fst .snd)
    (fun _ => EC.seq .fst .snd)
  have hp := update_paid R.spec t d
  let b := a.relabel (q:=Fuse.run R.spec t d) (by rw [Listing.order];rfl)
  let e := b.transfer (d:=fuseCost m+1) (b:=20) hp (by omega)
    (by rw [Nat.add_sub_cancel_left, Nat.one_mul,Listing.length];omega)
  have h : Survey l (Fintype.card (Line m)) 3 := Survey.listing (Line m)
  let r := EF'.fund l h e hp
  exact r

noncomputable def branchAt (t : Ends m) (s : Bool) (x y : Line m) :
    Flow (Arg m) (Arg m) (Option (Change m)) :=
  Flow.test (lhs t)
    (Flow.test (rhs t)
      (Flow.test (Fuse.equal x y)
        (Flow.ret (if s then none else some ⟨x,x,true⟩))
        (Flow.ret (some ⟨x,y,false⟩)))
      (Flow.ret (some ⟨x,x,true⟩)))
    (Flow.test (rhs t) (Flow.ret (some ⟨y,y,true⟩)) (Flow.ret none))

def branch (t : Ends m) (s : Bool) (x y : Line m) :
    EF (branchAt t s x y) 128 0 := by emit_ef

def decideChange (R : Routing m) (t : Ends m) (s : Bool) :
    EF (choose R.spec t s) 128 (2*toll m+65) := by
  let q := Online.join (R.get t.l) (R.get t.r)
  let e := branch t s q.val.1 q.val.2
  exact ((EF'.charge q ((R.get_cost _).join (R.get_cost _)) e).pad
    (b:=2*toll m+65) (by omega)).relabel (by
      simp only [q,Online.join,R.get_val];rfl)

def enterAt (m : ℕ) : EC (Fuse.enter m) 128 5 := by emit_ec

def saveAt (d : Change m) : EC (save d) 128 4 := by emit_ec

def checkAt (t : Ends m) :
    EC (Code.seq (Fuse.enter m) (same t)) 128 6 := by emit_ec

end Rank2.OnlineLocal.Fusion
