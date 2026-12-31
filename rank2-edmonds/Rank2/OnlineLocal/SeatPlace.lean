import Rank2.OnlineLocal.SeatOrder
import Rank2.Internal.SeatBatch
import Rank2.Auto.Emit

/-! The old tape stores each tag as an index. The representation
of its layout is updated immediately when the tape is changed. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal.Assign
open Online Local Local.Layout.Seat Large Internal
variable {m q : ℕ} {W : Wire}

def fee (m q : ℕ) := 3*price m + 3*price q + 256

def diff (i : Fin m) (j : Fin q) : EC (differs i j) 64 0 := by emit_ec

def newSite (q : ℕ) (i : Fin m) : EC (fresh (q:=q) i) 64 0 :=
  rangeLoop q (P:=fun l => EC (Frag.everyList (differs i) l) 64 0)
    (fun _ => EC.flag true)
    (fun j _ ih => EC.cond (diff i j) (fun _ => ih ()) (fun _ => EC.flag false))

def locate (q : ℕ) : EF (vacancy (List.finRange q)) 64 1 :=
  rangeLoop q (P:=fun l => EF (vacancy l) 64 1) (fun _ => EF.ret none)
    (fun j _ ih => (EF'.test (view:=id)
      (EC.le (EC.atIdx .arg j) (EC.number 0)) (fun _ => EF.ret (some j))
      (fun _ => ih ())).pad)

def edit (s : Seats m q) (i : Fin m) :
    (v : Option (Fin q)) → EF' (write s.spec i v) Seats.spec 64 (3*price q+3*price m+122)
  | none => (EF'.ret s).pad (by omega)
  | some j =>
    let e : EC (commit i j) 64 0 := EC.write .arg (.addr j) (.number _)
    let r := EF'.exec (view:=Seats.spec) e (s.place i j).val
    let y := EF'.charge _ (s.place_cost i j) r
    (y.pad (b:=3*price q+3*price m+122) (by omega)).relabel (by rw [s.place_val];rfl)

def insertAt (s : Seats m q) (i : Fin m) :
    EF' (push s.spec i) Seats.spec (fee m q) 0 :=
  let e := (locate q).bind (f:=write s.spec i) (out:=Seats.spec) (edit s i)
  have hc : 64 ≤ fee m q := by unfold fee;omega
  EF'.test ((newSite q i).mono hc le_rfl)
    (fun _ => e.mono hc le_rfl) (fun _ => EF'.ret s) (by unfold fee;omega)

def fill (l : List (Fin m)) : ∀ s : Seats m q, EF' (loop s.spec l) Seats.spec (fee m q+1) 1 :=
  traverse (P:=fun l : List (Fin m) =>
    ∀ s : Seats m q, EF' (loop s.spec l) Seats.spec (fee m q+1) 1)
    (fun _ s => EF'.ret s)
    (fun i l ih s => (insertAt s i).next (out:=Seats.spec) (f:=fun s => loop s l)
      (fun t => ih () t) (EF'.Pays.test _ _ _) le_rfl) l

def enqueue (s : Seats m q) (S : Bag (Fin m)) :
    EF' (Layout.Seat.enqueue s.spec S.view) Seats.spec (fee m q+1) (price m+26) :=
  let f := (sorted (Tape q) S).mono (d:=fee m q+1) (by unfold fee;omega) le_rfl
  f.bind (out:=Seats.spec) (f:=loop s.spec) fun l => fill l s

def start (W : Wire) (s : Seats m q) :
    EC (Layout.Seat.begin (W:=W) s.spec) (fee m q+1) 2 := by
  unfold Layout.Seat.begin
  refine EC.tab (a:=0+(price q+20)+1) (fun j => ?_) ?_
  · let u := (s.get j).val
    let v := u.elim 0 (fun i => i.val+1)
    exact (EC.charge (s.get j) (s.get_cost j) (EC.number v
      (by unfold fee;omega))).relabel (by simp only [v,u,s.get_val,tag])
  · rw [show Listing.fee (Fin q) = 1 from rfl]
    unfold fee;omega

def one (W : Wire) (s : Seats m q) (S : Bag (Fin m)) :
    EF' (placeAll (W:=W) s.spec S.view) Seats.spec (fee m q+1) (price m+34) :=
  ((enqueue s S).onData (start W s)).pad (by omega)

def three (W : Wire) (s : Seats m q) (A B C : Bag (Fin m)) :
    EF' (placeThree (W:=W) s.spec A.view B.view C.view) Seats.spec
      (fee m q+1) (3*price m+88) := by
  let x := (enqueue s A).bind (out:=Seats.spec)
    (f:=fun u => (Layout.Seat.enqueue u B.view).bind fun w => Layout.Seat.enqueue w C.view)
    fun t => (enqueue t B).bind (out:=Seats.spec)
      (f:=fun w => Layout.Seat.enqueue w C.view) (fun w => enqueue w C)
  exact (x.onData (start W s)).pad (by omega)

end Rank2.OnlineLocal.Assign
