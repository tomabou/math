import Rank2.OnlineLocal.SeatPlace
import Rank2.Internal.SeatPacket
import Rank2.Internal.SeatScatter

/-! A secondary layout collects the packet of distinct sites.
Every branch reads only the occupied control record at the present
position and, if selected, inserts or writes one entry. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal.Assign
open Online Local Local.Layout.Seat Large
variable {m q : ℕ}

theorem fee_large (m q : ℕ) : 128 ≤ fee m q := by unfold fee;omega

def occupied (W : Wire) (s : Seats m q) (j : Fin q) :
    EC (Code.number (tag (s.spec.slot j)) : Code W Index) (fee m q+1) (price q+21) := by
  let u := (s.get j).val
  let v := u.elim 0 (fun i => i.val+1)
  let a := EC.number (A:=W) (c:=fee m q+1) v (by unfold fee;omega)
  let z := EC.charge (s.get j) (s.get_cost j) a
  exact (z.pad (b:=price q+21) (by omega)).relabel (by simp only [v,u,s.get_val,tag])

def unpack (s : Seats m q) :
    EF' (inspect s.spec (List.finRange q)) Bag.view (fee m q+1) 1 := by
  have hc : 128 ≤ fee m q := fee_large m q
  refine rangeLoop q (P:=fun l => EF' (inspect s.spec l) Bag.view (fee m q+1) 1)
    (fun _ => (EF'.ret (view:=Bag.view) (Bag.empty (Fin m))).relabel (by simp [inspect]))
    (fun j l ih => ?_)
  rw [inspect]
  let a : EC (read j) (fee m q+1) 0 := EC.atIdx .arg j (by omega)
  let c := a.le (EC.number 0 (by omega)) (by omega)
  refine (EF'.test c (fun _ => ih ()) (d:=price m+price q+24)
    (fun _ => ?_) (by unfold fee;omega)).pad
  rw [← s.get_val]
  cases he : (s.get j).val with
  | none => exact (EF'.charge _ (s.get_cost j) (ih ())).pad (by omega)
  | some i =>
    let e := (ih ()).mapRun (f:=insert i) (out:=Bag.view)
      (fun t => t.put i true) (fun t => t.put_cost i true) (fun t => t.put_true i)
    exact (EF'.charge _ (s.get_cost j) e).pad
      (by rw [show Address.span (Fin m) = m from rfl];omega)

def gatherAt (W : Wire) (q : ℕ) (B C : Bag (Fin m)) :
    EF' (gather (W:=W) q B.view C.view) Bag.view (fee m q+1) (2*price m+64) := by
  let s := Seats.empty m q
  let e := (enqueue s B).bind (out:=Bag.view)
    (f:=fun y => (Layout.Seat.enqueue y C.view).bind fun z => inspect z (List.finRange q))
    fun y => (enqueue y C).bind (out:=Bag.view)
      (f:=fun z => inspect z (List.finRange q)) unpack
  exact ((e.onData (start W s)).pad (b:=2*price m+64) (by omega)).relabel
    (by simp [gather,s])

def scatterAt (s : Seats m q) : EC (scatter s.spec) (fee m q+1) 2 := by
  have hc := fee_large m q
  refine rangeLoop q (P:=fun l => EC (scatterList s.spec l) (fee m q+1) 2)
    (fun _ => EC.tab (fun _ => EC.lit false (by omega)) (by
      rw [show Listing.fee (Fin m) = 1 from rfl];omega)) (fun j l ih => ?_)
  rw [scatterList]
  let c := (occupied (Point q) s j).le (EC.number 0 (by omega)) (by unfold fee;omega)
  refine (EC.cond c (fun _ => ih ()) (d:=price q+24)
    (fun _ => ?_) (by unfold fee;omega)).pad
  rw [← s.get_val]
  cases he : (s.get j).val with
  | none => exact (EC.charge _ (s.get_cost j) (ih ())).pad (by omega)
  | some i =>
    let e := (ih ()).write (EC.addr i (by omega)) (EC.atIdx .arg j (by omega)) (by omega)
    exact (EC.charge _ (s.get_cost j) e).pad (by omega)

end Rank2.OnlineLocal.Assign
