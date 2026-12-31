import Rank2.OnlineLocal.Visit
import Rank2.OnlineLocal.Yard
import Rank2.OnlineLocal.Ledger
import Rank2.Cued.Pass

/-! Sequence the plan. At most m headers are visited, and the
initial m ownership cells pay for all these control frames, even if
a later query fails. No list length is evaluated by the recursion. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal.Visit
open Online Local Local.Round Forest
variable {m d k c b : ℕ}

def chargeOne (m b : ℕ) := visitExtra m b + (price m+20)+1+1

def walkAt (e : Device d m k c b) (u : Records m) (P : Directory m) :
    (l : List (Fin m)) → FF' (walkFrom e.spec u.spec P.spec.start l) Register.spec
      (visitFee m k c b) (l.length*chargeOne m b+2)
  | [] => by
    rw [List.length_nil,Nat.zero_mul,Nat.zero_add,walkFrom,←Register.empty_spec]
    exact FF'.label (view:=Register.spec) (Register.empty m)
  | i::l => by
    rw [walkFrom,List.length_cons,Nat.succ_mul]
    let z := walkAt e u P l
    refine (FF'.bind z (next:=Register.spec) (b':=visitExtra m b+(price m+20)+1)
      (q:=fun s => visitFrom e.spec u.spec s i (P.spec.start i)) (fun s => ?_)).pad
      (b:=l.length*chargeOne m b+chargeOne m b+2)
      (by unfold chargeOne;omega)
    let v := P.start.fetch Directory.header i
    exact FF'.charge v (P.start.fetch_cost Directory.header i) (visitAt e u s i v.val.2)

def initialAt (d m : ℕ) : EC (start d m) 32 4 := by emit_ec

theorem initial_paid (d m : ℕ) : EC.Pays (start d m) m := by
  apply EC.Pays.right
  simpa only [Fintype.card_fin] using
    EC.Pays.tab (fun _ : Fin m => (Code.number 0 : Code (State d m) _))

def walkFee (m k c b : ℕ) := visitFee m k c b+32+chargeOne m b

def runAt (e : Device d m k c b) (u : Records m) (z : Roll m) :
    FF' (Flow.after (start d m) (walkFrom e.spec u.spec (plan z).1 (plan z).2))
      Register.spec (walkFee m k c b) 7 := by
  let w := (walkAt e u z.1 z.2.val).mono (c':=visitFee m k c b+32)
    (b':=m*chargeOne m b+2) (Nat.le_add_right ..)
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ z.2.property) _)
  exact FF'.prefix ((initialAt d m).mono (Nat.le_add_left ..) le_rfl) w (initial_paid d m)

def passFee (m k c b : ℕ) := walkFee m k c b+yardFee m+1

def passAt (e : Device d m k c b) (u : Records m) :
    FF' (Round.pass e.spec u.spec) Bundle.spec (passFee m k c b) 54 := by
  have hc : 64 ≤ passFee m k c b := by unfold passFee yardFee;omega
  let t := (planAt u.route).mono (d:=passFee m k c b) (by unfold passFee;omega) le_rfl
  let y := (t.onData ((weightAt d m).mono hc le_rfl)).forest
  unfold Round.pass
  refine (FF'.bind y (next:=Bundle.spec) (b':=10)
    (q:=fun z => (Flow.after (start d m) (walkFrom e.spec u.spec z.1 z.2)).bind
      (fun s => Flow.send (V:=fun _ : Jobs m => State d m) s.tasks .fst))
    (fun z => ?_)).pad (b:=54)
  let v := (runAt e u z).mono (c':=passFee m k c b) (by unfold passFee;omega) le_rfl
  exact v.bind (next:=Bundle.spec) (b':=2)
    (q:=fun s => Flow.send (V:=fun _ : Jobs m => State d m) s.tasks .fst)
    (fun s => FF'.send (view:=Bundle.spec) (V:=fun _ : Jobs m => State d m) s.tasks EC.fst)

end Rank2.OnlineLocal.Visit
