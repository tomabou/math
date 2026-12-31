import Rank2.OnlineLocal.SparseSeek
import Rank2.OnlineLocal.Choice
import Rank2.OnlineLocal.ShapeIndex
import Rank2.OnlineLocal.IterateCode

/-! Detect an overlap without scanning unvisited members of the
current trail. In the owner array itself the second search is a
short-circuit ordinal scan. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal.Visit
open Online Local Local.Round Forest
variable {m d : ℕ}

def activeAt (i : Fin m) : EC (busy i) 64 0 := by emit_ec
def namesAt (i j : Fin m) : EC (names i j) 64 0 := by emit_ec

def searchFee (m : ℕ) := 64+price m

def overlap (S : Bag (Fin m)) : EF (detect S.view) (searchFee m) 5 := by
  unfold detect
  refine EF'.split (label:=id) (b:=3) (S.search activeAt (by decide))
    (fun _ => ?_) (fun i => ?_)
  · exact (EF.ret none).pad
  let v := (OnlineLocal.seek (namesAt i) (by decide)).mono
    (d:=searchFee m) (by unfold searchFee;omega) le_rfl
  exact v.bind (out:=id) (f:=fun j => .ret (j.map (fun s => (s,i))))
    (fun j => EF.ret (j.map (fun s => (s,i))))

def searchAt (d : ℕ) (S : Bag (Fin m)) :
    FF' (Round.search d S.view) id (searchFee m) 18 :=
  ((overlap S).rightSide (State d m)).forest.pad

theorem paint_floor (x : ℕ) (l : List (Fin m)) :
    EC.Pays (paintList x l) l.length := by
  induction l with
  | nil => intro K _ _ h y;exact Nat.zero_le _
  | cons i l ih =>
    intro K _ _ h y
    rw [paintList,Code.run,Run.bind_work,List.length_cons]
    exact Nat.add_le_add (ih K h y) (EC.Pays.write _ _ _ K h _)

def markAt (x : ℕ) : (l : List (Fin m)) → EC (paintList x l) 34 (l.length+1)
  | [] => .arg
  | i::l => (markAt x l).seq (.write .arg (.addr i) (.number x))

def paintAt (x : ℕ) (l : List (Fin m)) : EC (paintList x l) 35 1 :=
  (markAt x l).transfer (paint_floor x l) (by decide) (by omega)

def stain (x : ℕ) (S : Bag (Fin m)) : EC (paint S.view x) (price m+51) (price m+18) := by
  let r := S.list
  have hs : Survey r r.val.length (price m+16) := by
    apply Survey.byCount S.list_cost
    have hl : r.val.length = S.count := by rw [show r.val = _ from S.list_val,length_ordered,S.card]
    rw [hl,Nat.mul_succ,Nat.add_mul]
    change price m * _+16 ≤ _
    omega
  exact ((EC.fund r hs (paintAt x r.val) (paint_floor x r.val)).mono (by omega) (by omega)).relabel
    (by rw [show r.val = _ from S.list_val];rfl)

def colorAt (d : ℕ) (S : Bag (Fin m)) (x : ℕ) :
    EC (color d S.view x) (searchFee m) (price m+22) :=
  (EC.pair .fst (.seq .snd ((stain x S).mono (by unfold searchFee;omega) le_rfl))).pad
    (by omega)

end Rank2.OnlineLocal.Visit
