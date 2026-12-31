import Rank2.OnlineLocal.Recover
import Rank2.OnlineLocal.Tasks
import Rank2.OnlineLocal.SeatPacket
import Rank2.Cued.Hit

/-! Simultaneous contact search. Reading prior causes, rebuilding
local inputs, combining packets and storing the resulting request
are all included in the runtime. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal.Visit
open Online Local Local.History Local.Round Forest
variable {m k d c b : ℕ}

noncomputable def pairSpec (t : Selector m × Selector m) := (t.1.spec,t.2.spec)

def pairAt (W : Wire) (R : Routing m) (i j : Line m) :
    EF' (masks (W:=W) R.spec i j) pairSpec (Selector.fee m 4+3) 12 :=
  (Selector.all W R i).bind (out:=pairSpec)
    (f:=fun p => (Lens.Mask.full R.spec j).map (fun q => (p,q)))
    (fun p => (Selector.all W R j).map (Prod.mk p) (fun _ => rfl))

def pairState (d : ℕ) (R : Routing m) (i j : Line m) :
    EF' (masks (W:=State d m) R.spec i j) pairSpec
      (Selector.fee m 4+3) (12+(3*toll m+64)+1) := by
  rw [←Block.stateWire_val]
  let D := Block.stateWire d m
  exact EF'.charge D.cost (Block.stateWire_cost d m) (pairAt D.val R i j)

def joinFee (m q c : ℕ) := Selector.fee m 4+3 + collideFee m + recoverFee m q c
def joinExtra (m b : ℕ) := 12+(3*toll m+64)+1 + (inputExtra m b+1+collideExtra m+1+1+(1+1)+1)+1

def joinAt (e : Device d m k c b) (u : Records m) (i j r : Fin m) (v w : Reason m) :
    EF (Round.join e.spec u.spec i j r v.spec w.spec)
      (joinFee m (k^2) c) (joinExtra m b) := by
  let t := joinFee m (k^2) c
  have hx : Selector.fee m 4+3 ≤ t := by unfold t joinFee;omega
  have hh : collideFee m ≤ t := by unfold t joinFee;omega
  have hy : recoverFee m (k^2) c ≤ t := by unfold t joinFee;omega
  let x := (pairState d u.route (i,v.axis) (j,w.axis)).mono hx le_rfl
  let f := (inputAt e u.route i j r v w).mono hy le_rfl
  unfold Round.join
  refine EF'.bind x (out:=id)
    (b:=inputExtra m b+1+collideExtra m+1+1+(1+1)+1) (fun p => ?_)
  let y := ((collideAt u v.before w.before p.1 p.2 k r).mono hh le_rfl).around
    (g:=fun _ => .fst) f (fun _ => EC.fst)
  exact y

def packetExtra (m : ℕ) := 2*price m+64+(3*toll m+64)+1

def packetAt (d k : ℕ) (U V : Bag (Fin m)) :
    EF' (Layout.Seat.gather (W:=State d m) (packet k) U.view V.view) Bag.view
      (Assign.fee m (packet k)+1) (packetExtra m) := by
  rw [←Block.stateWire_val]
  let D := Block.stateWire d m
  exact EF'.charge D.cost (Block.stateWire_cost d m)
    (Assign.gatherAt D.val (2*k^2) U V)

def coupleExtra (m : ℕ) := 2+(toll m+2*price m+60)+1

def coupleAt (d : ℕ) (u : Records m) (i j : Fin m) (S : Bag (Fin m)) (h : Line m) :
    FF' (Flow.label (A:=State d m) (pairWith u.spec i j S.view h))
      Bundle.spec c (coupleExtra m) := by
  let r := Bundle.couple u i j S h
  let f := FF'.label (A:=State d m) (c:=c) (view:=Bundle.spec) r.val
  exact (FF'.charge r (Bundle.couple_cost u i j S h) f).relabel
    (by rw [show r.val.spec = _ from Bundle.couple_spec u i j S h])

def contactFee (m k c : ℕ) := joinFee m (k^2) c + (Assign.fee m (packet k)+1)
def pairExtra (m b : ℕ) := joinExtra m b+1 + (packetExtra m+1+coupleExtra m+1)+1

def pairAtSite (e : Device d m k c b) (u : Records m) (i j r : Fin m) (v w : Reason m) :
    FF' ((takeFlow (Round.join e.spec u.spec i j r v.spec w.spec)).bind fun z =>
      (takeFlow (Layout.Seat.gather (packet k) v.spec.before w.spec.before)).bind fun P =>
        Flow.label (pairWith u.spec i j P z))
      Bundle.spec (contactFee m k c) (pairExtra m b) := by
  let a := (joinAt e u i j r v w).forest.mono (c':=contactFee m k c) (Nat.le_add_right ..) le_rfl
  let y := (packetAt d k v.before w.before).forest.mono (c':=contactFee m k c)
    (Nat.le_add_left ..) le_rfl
  refine FF'.bind a (next:=Bundle.spec)
    (b':=packetExtra m+1+coupleExtra m+1) (fun h => ?_)
  refine FF'.bind y (next:=Bundle.spec) (b':=coupleExtra m) (fun S => ?_)
  exact coupleAt d u i j S h

def contactExtra (m b : ℕ) := pairExtra m b + (price m+20)+1 + (price m+20)+1

def contactAt (e : Device d m k c b) (u : Records m) (i j r : Fin m) (v w : Path m) :
    FF' (contact e.spec u.spec i j r v.spec w.spec)
      Bundle.spec (contactFee m k c) (contactExtra m b) :=
  let x := v.reason r
  let y := w.reason r
  FF'.charge x (v.reason_cost r) (FF'.charge y (w.reason_cost r) (pairAtSite e u i j r x.val y.val))

end Rank2.OnlineLocal.Visit
