import Rank2.OnlineLocal.Records
import Rank2.OnlineLocal.Survey
import Rank2.Internal.FuseBook
import Rank2.Auto.Emit

/-! Update of a single coefficient, its representative and the
matching control records. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal.Fusion
open Online Local Local.Flat Local.Fuse Large
variable {m c : ℕ}

def scale (t : Ends m) (d : Change m) : EC (multiplier t d) 128 0 := by
  unfold multiplier
  split <;> emit_ec

def patchCell (t : Ends m) (d : Change m) (i : Line m) :
    EC (Fuse.write t d i) 128 16 := by emit_ec [@scale]

def sameRoot (i j : Line m) : EC (matchRoot i j) 128 0 := by emit_ec

def first (R : Routing m) (hc : toll m+64 ≤ c) : EC (start R.spec) c 8 := by
  unfold start
  refine EC.pair (EC.pair .arg .fst) (EC.tab (a:=0+(toll m+24)+1) (fun i => ?_) ?_)
  · exact (EC.charge (R.get i) (R.get_cost i)
      (EC.number (index (R.get i).val) (by omega))).relabel (by rw [R.get_val])
  · rw [show Listing.fee (Line m) = 3 from rfl]
    omega

theorem first_paid (R : Route m) : EC.Pays (start R) (Fintype.card (Line m)) :=
  (EC.Pays.tab _).right

def edit (t : Ends m) (d : Change m) (i : Line m) (Y : Routing m)
    (hc : 2*toll m+256 ≤ c) :
    EF' (Flow.test (matchRoot i d.i) (Flow.exec (Fuse.write t d i) (setOne Y.spec d i))
      (Flow.ret Y.spec)) Routing.spec c 0 := by
  let e := (patchCell t d i).mono (d:=c) (by omega) le_rfl
  let h := (sameRoot i d.i).mono (d:=c) (by omega) le_rfl
  let v := EF'.exec (view:=Routing.spec) e (Y.set d i).val
  exact EF'.test h (fun _ => EF'.charge _ (Y.set_cost d i)
    (v.relabel (q:=Flow.exec _ (setOne Y.spec d i)) (by rw [Y.set_val])))
    (fun _ => EF'.ret Y) (by omega)

def scan (R : Routing m) (t : Ends m) (d : Change m) (hc : 2*toll m+256 ≤ c) :
    (l : List (Line m)) → EF' (walk R.spec t d l) Routing.spec c (1+l.length)
  | [] => EF'.ret R
  | i::l => (scan R t d hc l).bind (out:=Routing.spec)
    (f:=fun Y => Flow.test (matchRoot i d.i) (Flow.exec (Fuse.write t d i) (setOne Y d i))
      (Flow.ret Y)) (fun Y => edit t d i Y hc)

end Rank2.OnlineLocal.Fusion
