import Rank2.OnlineLocal.Bool
import Rank2.OnlineLocal.Room
import Rank2.OnlineLocal.Questions
import Rank2.ExpandPass.Grow

/-! Expansion pays for its recursion out of the comparison with
the cached area size. A recursive call is opened only on a new
witness, and stores a pointer to the preceding sparse set. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal.Visit
open Online Local Local.Round Forest
variable {m d k c b : ℕ}

def advanceCost (m q c b : ℕ) :=
  growthCost m q c + overhead m b + 2*price m + 128

def expandAt (e : Device d m k c b) (R : Routing m) (i : Fin m) :
    (n : ℕ) → (t : Path m) →
    FF' (pursue e.spec R.spec i n t.spec) Path.spec (advanceCost m (k^2) c b) 2
  | 0,t => FF'.label t
  | n+1,t => by
    rw [pursue]
    refine FF'.offsetBit (view:=Path.spec)
      (b:=overhead m b+(2*price m+43)+1) (roomAt (State d m) k t.area)
      (fun _ => ?_) (fun _ => ?_) (room_paid _ _ _)
      (by unfold advanceCost;omega) (by unfold advanceCost;omega) le_rfl
    · simp only [ite_true]
      let v := (growAt e R i t.area).mono (c':=advanceCost m (k^2) c b)
        (by unfold advanceCost;omega) le_rfl
      refine FF'.split (view:=Path.spec) (b:=2*price m+43) v (fun _ => ?_) (fun j => ?_)
      · exact (FF'.label t).pad (by omega)
      · let r := t.add j.1 j.2
        let x := FF'.charge r (t.add_cost j.1 j.2) (expandAt e R i n r.val)
        exact x.relabel (by rw [show r.val.spec = _ from t.add_spec j.1 j.2]) |>.pad (by omega)
    · simp only [Bool.false_eq_true,ite_false]
      exact (FF'.label t).pad (by omega)

end Rank2.OnlineLocal.Visit
