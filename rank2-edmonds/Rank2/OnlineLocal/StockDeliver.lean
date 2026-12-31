import Rank2.OnlineLocal.StockChange
import Rank2.OnlineLocal.SeatPacket

/-! Form the incoming stripe, place it, and construct the child
handle by scanning the newly displayed layout. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal.Stock
open Online Local Local.History Large
variable {m k N q : ℕ}

abbrev Parcel (m q : ℕ) := Seats m q × Bag (Fin m)
noncomputable def parcel (x : Parcel m q) : Layout m q × Area m := (x.1.spec,x.2.view)

def deliver (W : Wire) (n : ℕ) (s : Seats m q) (A B C : Bag (Fin m)) :
    EF' (Layout.Seat.deliver (W:=W) n s.spec A.view B.view C.view)
      parcel (Assign.fee m q+Assign.fee m n+2) (4*price m+128) := by
  let c := Assign.fee m q+Assign.fee m n+2
  let e := (Assign.gatherAt W n B C).mono (d:=c) (by unfold c;omega) le_rfl
  unfold Layout.Seat.deliver
  refine (e.bind (b:=2*price m+63) (fun U => ?_)).pad (by omega)
  let r := (Assign.enqueue s A).bind (out:=Seats.spec)
    (f:=fun t => Layout.Seat.enqueue t U.view) (fun t => Assign.enqueue t U)
  exact (((r.onData (Assign.start W s)).map (fun z => (z,U)) (fun _ => rfl))).mono
    (by unfold c;omega) (by omega)

def dispatch (s : Stock m k N) (t : Slip m) (S : Bag (Fin m)) (d : ℕ) :
    EF' (s.spec.dispatch t.spec S.view d N) (parcel (q:=width k))
      (Assign.fee m (width k)+Assign.fee m (capacity k)+2)
      (4*price m+3*price (N+1)+256) := by
  let e := deliver (Shelf.Input d m k N) (capacity k) (s.old t).val.table
    (s.item t.key).val.offset t.part S
  exact (EF'.charge _ (s.old_cost t) (EF'.charge _ (s.item_cost t.key) e)).pad (by omega)

def domain (W : Wire) (s : Seats m q) :
    EF' (Meter.domain (W:=W) s.spec) Bag.view (Assign.fee m q+1) 9 :=
  (Assign.unpack s).onData (Assign.start W s)

def cross (W : Wire) (t : Slip m) (k : ℕ) :
    EC (Meter.cross (W:=W) t.spec k) 128 0 := by
  change EC (Internal.Frag.both
    (.le (.plus (.number t.hops) (.number 1)) (.number k))
    (.le (.number k) (.plus (.number t.hops) (.number 1))) : Code W Flag) 128 0
  emit_ec

def issue (W : Wire) (s : Stock m k N) (t : Slip m)
    (v : Seats m (width k)) (U : Bag (Fin m)) :
    EF' (Meter.issue (W:=W) s.spec t.spec v.spec U.view)
      Slip.spec (Assign.fee m (width k)+1) 10 := by
  have hc := Assign.fee_large m (width k)
  unfold Meter.issue
  refine (domain W v).bind (b:=0) (fun P => ?_)
  let e := (cross W t k).mono (d:=Assign.fee m (width k)+1) (by omega) le_rfl
  refine EF'.test e (b:=1) (d:=1) (fun _ => ?_) (fun _ => ?_) (by omega)
  · exact (EF'.ret (view:=Slip.spec) (A:=W) ⟨s.size,0,.empty _,P⟩).relabel
      (by simp [Slip.spec,spec])
  exact EF'.ret (view:=Slip.spec) ⟨t.key,t.hops+1,U,P⟩

end Rank2.OnlineLocal.Stock
