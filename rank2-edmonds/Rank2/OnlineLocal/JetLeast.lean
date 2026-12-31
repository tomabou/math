import Rank2.OnlineLocal.JetScan

/-! Select silent sites, charge their sparse enumeration to the
tests, then traverse the resulting subset for a minimum candidate. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal.Series
open Online Local Local.Sweep Large
variable {m : ℕ}

def silentAt (i : Fin m) : EC (bothZero i) 64 0 := by emit_ec

def silentList :
    (l : List (Fin m)) → EF (strip l) 64 1
  | [] => EF.ret []
  | i::l =>
    (EF'.test (view:=id) (silentAt i)
      (fun _ => (silentList l).map (f:=List.cons i) (List.cons i) (fun _ => rfl))
      (fun _ => silentList l)).pad

theorem silent_paid (l : List (Fin m)) : Must (strip l) l.length := by
  induction l with
  | nil => exact Must.zero _
  | cons i l ih => rw [strip];exact (ih.map (List.cons i)).test ih

def silent (S : Bag (Fin m)) :
    EF (strip (ordered S.view)) (64+(price m+16)) (1+(price m+16)+1) := by
  let r := S.list
  have hs : Survey r r.val.length (price m+16) := by
    apply Survey.byCount S.list_cost
    have hl : r.val.length = S.count := by rw [show r.val = _ from S.list_val,length_ordered,S.card]
    rw [hl,Nat.mul_succ,Nat.add_mul]
    change price m * _+16 ≤ _
    omega
  exact (EF'.fund r hs (silentList r.val) (silent_paid r.val).pays).relabel
    (by rw [show r.val = _ from S.list_val])

def leastFee (m : ℕ) := scanFee m + price m+80
def leastExtra (m : ℕ) := seeExtra m + price m+22

def leastAt (S U : Bag (Fin m)) (z t : Selector m) (k : ℕ) (i : Fin m) :
    EF (leastFor S.view U.view z.spec t.spec k i) (leastFee m) (leastExtra m) := by
  let n := 2*(k^2+1)
  let p := (seeAt S U z t n i).mono (d:=leastFee m) (by unfold leastFee scanFee;omega) le_rfl
  let q := (silent S).mono (d:=leastFee m) (by unfold leastFee;omega) le_rfl
  unfold leastFor
  refine (EF'.bind p (out:=id) (b:=price m+20) (f:=fun c =>
    (strip (ordered S.view)).bind fun r =>
      scan S.view U.view z.spec t.spec n r (initial i c))
    (fun c => ?_)).pad (b:=leastExtra m) (by unfold leastExtra;omega)
  refine (EF'.bind q (out:=id) (b:=1)
    (f:=fun r => scan S.view U.view z.spec t.spec n r (initial i c))
    (fun l => ?_)).pad (b:=price m+20) (by omega)
  exact ((scanAt S U z t n l ((suggest i c).getD ⟨(i,0),0,0⟩)).mono (d:=leastFee m)
    (by unfold leastFee;omega) le_rfl).relabel (by rw [suggest_eq];rfl)

end Rank2.OnlineLocal.Series
