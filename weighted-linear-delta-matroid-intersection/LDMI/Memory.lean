import LDMI.Summation
import LDMI.Bank

/-! Concrete retained layouts. In particular a guide has at most
cubic size: two quadratic arrays per label. No matching or proof of
optimality is a field of an accumulator. -/
namespace LDMI.Range
variable {K W V E X Y : Type} {m : Scale K W} (v : Range m V)
open SpaceOf

def square : SpaceOf m (Mat V K) 2 5 := ((field m).arr v).arr v
def distances : SpaceOf m (Mat V W) 2 5 := ((weight m).arr v).arr v
def pointer : SpaceOf m (V → V) 1 3 := (idx v).arr v
def relation : SpaceOf m (V → V → Bool) 2 5 := ((bit m).arr v).arr v
def dual : SpaceOf m (Dual V W) 2 18 :=
  ((mask v).pair (((mask v).arr v).pair (((weight m).arr v).pair ((weight m).arr v)))).pack .dual
def state : SpaceOf m (State V K W) 2 33 :=
  ((mask v).pair ((mask v).pair (v.dual.pair v.square))).pack .state
def wide : SpaceOf m (Wide V K W) 2 15 :=
  (v.square.pair (((weight m).arr v).pair v.pointer)).pack .wide
def menu : SpaceOf m (Menu V) 2 15 :=
  ((mask v).pair (v.relation.pair ((mask v).arr v))).pack .menu
def guide : SpaceOf m (V → Menu V) 3 17 := v.menu.arr v
def wood : SpaceOf m (Wood V) 3 55 :=
  (v.guide.pair ((mask v).pair ((mask v).pair ((mask v).pair
    (v.pointer.pair (v.pointer.pair (v.pointer.pair ((mask v).pair v.relation)))))))).pack .wood
def desk : SpaceOf m (Desk V K W) 3 52 := v.state.pair v.guide
def scene : SpaceOf m (Scene V K W) 3 97 := v.state.pair (v.distances.pair v.wood)
def round : SpaceOf m (Round V K W) 3 93 :=
  v.desk.sum (v.state.pair (mask v)).opt
def job : SpaceOf m (Job V K W) 3 59 := v.desk.pair ((mask v).pair (idx v))

def input (e : Range m E) (l : Range m (E ⊕ X)) (r : Range m (E ⊕ Y)) :
    SpaceOf m (Input E X Y K W) 2 25 :=
  (l.square.pair ((mask l).pair (r.square.pair ((mask r).pair ((weight m).arr e))))).pack .input
end LDMI.Range
