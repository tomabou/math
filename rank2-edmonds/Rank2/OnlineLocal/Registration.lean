import Rank2.OnlineLocal.StockAsk
import Rank2.OnlineLocal.Send
import Rank2.OnlineLocal.SeatPublish
import Rank2.Register.Batch

/-! One registration moves from original coordinates to a saved
square instance, asks a query and publishes the resulting links. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal.Registration
open Online Local Local.History Forest
variable {m k N d c b : ℕ}

abbrev Request (m : ℕ) := Slip m × Bag (Fin m)
abbrev Logbook (m k N : ℕ) := Stock m k N × Records m
noncomputable def request (o : Request m) : Wish m := ⟨o.1.spec,o.2.view⟩
noncomputable def book (l : Logbook m k N) : History.Tag m k := (l.1.spec,l.2.spec)

def fee (m k N c : ℕ) := Stock.askFee m k N c+Assign.publishFee m (width k)
def extra (m N b : ℕ) := Stock.askExtra m N b+48

def enroll (s : Stock m k N) (o : Request m) (a : Records m)
    (v : Stock.Response m k N) (d : ℕ) :
    FF' (History.enroll d N s.spec (request o) a.spec v.spec) (book (N:=N))
      (Assign.publishFee m (width k)) 38 := by
  let u : EC (showEq d m k N) (Assign.publishFee m (width k)) 7 :=
    .pair (.seq .snd .snd) (.seq .fst .snd)
  let y : EC (together d m k N) (Assign.publishFee m (width k)) 15 :=
    .pair (.pair (.seq .fst (.seq .fst (.seq .fst .fst))) (.seq .fst (.seq .snd .fst))) .snd
  let z := (Assign.publish v.table v.route v.slip a).around
    (g:=fun _ => together d m k N) u (fun _ => y)
  exact z.relay (out:=book) (f:=fun j => (v.shelf.spec,j))
    (fun r => (v.shelf,r)) (fun _ => rfl)

def register (e : Runner d (width k) 2 c b) (l : Logbook m k N) (o : Request m) :
    FF' (History.register N e.routine.spec l.1.spec (request o) l.2.spec) (book (N:=N))
      (fee m k N c) (extra m N b) := by
  have ha : Stock.askFee m k N c ≤ fee m k N c := Nat.le_add_right ..
  have hb : Assign.publishFee m (width k) ≤ fee m k N c := Nat.le_add_left ..
  let z := (l.1.ask o.1 o.2 e).mono ha le_rfl
  let x : EC (.fst : Code (Source d m k N) (Shelf.Input d m k N)) (fee m k N c) 1 := .fst
  unfold History.register
  exact ((FF'.after x z).retain.bind
    (fun v => (enroll l.1 o l.2 v d).mono hb le_rfl)).pad (by unfold extra;omega)

theorem register_paid (e : Runner d (width k) 2 c b) (l : Logbook m k N) (o : Request m) :
    Needs (History.register N e.routine.spec l.1.spec (request o) l.2.spec) := by
  let x : EC (.fst : Code (Source d m k N) (Shelf.Input d m k N)) 1 1 := .fst
  exact ((Needs.before x (Stock.ask_paid l.1 o.1 o.2 e.routine.spec)).retain).bind _

def batchFee (m k N c b : ℕ) := fee m k N c + extra m N b + 1

def batch (e : Runner d (width k) 2 c b) :
    (q : List (Request m)) → (l : Logbook m k N) →
      FF' (History.batch N e.routine.spec (q.map request) (book l)) (book (N:=N))
        (batchFee m k N c b) (extra m N b+1)
  | [],l => (FF'.label (view:=book) l).pad (by unfold extra;omega)
  | o::q,l =>
    (register e l o).offset
      (q:=History.batch N e.routine.spec (q.map request))
      (next:=book) (fun u => batch e q u) (register_paid e l o)
      (by unfold batchFee;omega) (by unfold batchFee;omega) le_rfl

end Rank2.OnlineLocal.Registration
