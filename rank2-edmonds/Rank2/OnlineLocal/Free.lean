import Rank2.OnlineLocal.Judge
import Rank2.OnlineLocal.Owners
import Rank2.Cued.Free

/-! No overlap. Retain the path, painting owner cells, or record
the request returned by the terminal and archived-equation checks. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal.Visit
open Online Local Local.Round Forest
variable {m k d c b : ℕ}

def storeExtra (m : ℕ) := price m+22+1+(2*price m+40)+1

def storeAt (d : ℕ) (s : Register m) (i : Fin m) (t : Path m) :
    FF' (Flow.send (V:=fun _ : Roster m => Desk d m)
      (s.spec.keep i t.spec) (color d t.spec.area (i.val+1)))
      Register.spec (searchFee m) (storeExtra m) := by
  let r := s.keep i t
  let z := FF'.send (V:=fun _ : Roster m => Desk d m) (view:=Register.spec) r.val
    (colorAt d t.area (i.val+1))
  exact (FF'.charge r (s.keep_cost i t) z).relabel (by rw [show r.val.spec = _ from s.keep_spec i t];rfl)

def freeFee (m q c : ℕ) := examineFee m q c+searchFee m+Register.fee m
def freeExtra (m b : ℕ) := examineExtra m b+12+(storeExtra m+logCost m+1)+1

def freeAt (e : Device d m k c b) (u : Records m) (s : Register m)
    (i : Fin m) (t : Path m) :
    FF' (Round.free e.spec u.spec s.spec i t.spec) Register.spec
      (freeFee m (k^2) c) (freeExtra m b) := by
  let z := (first (examine e u i t.area s.tasks.skip) (Owners m)).mono
    (c':=freeFee m (k^2) c) (by unfold freeFee;omega) le_rfl
  unfold Round.free
  refine maybe (view:=Bundle.spec) (out:=Register.spec) (b:=storeExtra m+logCost m+1)
    z (fun _ => ?_) (fun f => ?_)
  · exact (storeAt d s i t).mono (by unfold freeFee;omega) (by omega)
  · exact (logAt d s f).forest.mono (by unfold freeFee;omega) (by omega)

end Rank2.OnlineLocal.Visit
