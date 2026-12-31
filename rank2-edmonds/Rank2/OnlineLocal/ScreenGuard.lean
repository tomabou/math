import Rank2.OnlineLocal.Choice
import Rank2.OnlineLocal.Screen
import Rank2.OnlineLocal.ShapeIndex

/-! Keep the abstract code of an exclusion predicate erased across
the inner list scan; a shared wire descriptor is explicitly charged. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal.LensRun
open Online Local Local.Lens Assign Keys.Tree.Permit
variable {m q c a : ℕ} {p : Exclude m}

def comparePart (s : Seats m q) (g : Guard (Exclude m)) (f : ∀ i, EC (g.spec i) c a)
    (t : Peers m q) (u : Pos s) :
    EF (once (tree m) (fun e => Code.seq (.seq .snd .fst) (g.spec e))
      (Square.equiv m (Layout.Seat.source s.spec u)) (Square.equiv m (relate s t u))
      (.atIdx (.seq .arg .fst) u.val) (.seq (.seq .arg .snd) .snd) (A:=View m q))
        (seekCost m c a) (lookExtra m q) :=
  compareSlot s f t u

def compareList (s : Seats m q) (g : Guard (Exclude m)) (f : ∀ i, EC (g.spec i) c a)
    (t : Peers m q) : (l : List (Pos s)) →
    EF (batch (tree m) (fun e => Code.seq (.seq .snd .fst) (g.spec e))
      (fun u : Pos s => Square.equiv m (Layout.Seat.source s.spec u))
      (fun u => Square.equiv m (relate s t u))
      (fun u => .atIdx (.seq .arg .fst) u.val) (.seq (.seq .arg .snd) .snd) l (A:=View m q))
      (scanCost m q c a) 1
  | [] => EF.ret none
  | i::l => by
    rw [batch]
    refine EF'.offsetOption (comparePart s g f t i) (label:=id) (b:=1)
      (fun _ => ?_) (fun j => ?_) (Must.pays (Block.begins _ _ _ _ _))
      (by unfold scanCost;omega) (by unfold scanCost;omega)
    · exact compareList s g f t l
    · exact EF.ret (some j)

def connectAt (s : Seats m q) (R : Routing q) :
    EF' (Layout.Seat.links (W:=Lens.Box m) s.spec R.spec)
      (peers s) (linksFee m q) (3*toll m+9) := by
  unfold Lens.Box
  rw [←Block.indexWire_val]
  let D := Block.indexWire m
  exact (EF'.charge D.cost (Block.indexWire_cost m)
    (resolve (Both (Table (Line m) Scalar) D.val) s R)).pad (by omega)

def screenGuard (s : Seats m q) (R : Routing q) (g : Guard (Exclude m))
    (f : ∀ i, EC (g.spec i) c a) :
    EF (screening s.spec R.spec g.spec) (scanCost m q c a) (3*toll m+11) := by
  let u := (connectAt s R).mono (d:=scanCost m q c a) (by unfold scanCost;omega) le_rfl
  unfold screening
  refine EF'.bind (out:=id) (b:=1) u fun l => ?_
  exact compareList s g f l.2 l.1

@[macro_inline] def screenAt (s : Seats m q) (R : Routing q) (f : ∀ i, EC (p i) c a) :
    EF (screening s.spec R.spec p) (scanCost m q c a) (3*toll m+11) :=
  Guard.call (P:=fun p => (∀ i, EC (p i) c a) →
    EF (screening s.spec R.spec p) (scanCost m q c a) (3*toll m+11)) (screenGuard s R) p f

end Rank2.OnlineLocal.LensRun
