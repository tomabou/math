import Rank2.OnlineLocal.SeatRead
import Rank2.OnlineLocal.Offset
import Rank2.Internal.SeatLinks

/-! The map from occupied positions to the source variables of
their class representatives. Absent entries fall back to the
position itself, including on branches with no usable partner. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal.Assign
open Online Local Local.Layout.Seat Large
variable {m q : ℕ}

abbrev Peers (m q : ℕ) := Memo (Line q) (Line m)

noncomputable def relate (s : Seats m q) (p : Peers m q) (u : Pos s) :=
  (p.view u.val).getD (source s.spec u)

def otherEnd (s : Seats m q) (p : Peers m q) (u : Pos s) : Run (Line m) :=
  chain (join (p.read u.val) (origin s u)) fun x => .step (x.1.getD x.2) 4

theorem otherEnd_val (s : Seats m q) (p : Peers m q) (u : Pos s) :
    (otherEnd s p u).val = relate s p u := by
  simp only [otherEnd,chain,join,Run.step,origin_val,relate,Memo.view]

theorem otherEnd_cost (s : Seats m q) (p : Peers m q) (u : Pos s) :
    Charge (otherEnd s p u) (toll q+(price q+36)+16+4+16) := by
  unfold otherEnd
  have h : Charge (p.read u.val) (toll q) := p.read_cost _
  exact Charge.chain (b:=4) (h.join (origin_cost s u)) (Charge.step _ _)

theorem relate_put (s : Seats m q) (p : Peers m q) (u : Pos s) (i : Line m) :
    relate s (p.put u.val i).val = Function.update (relate s p) u i := by
  funext v
  by_cases h : v.val=u.val
  · have he : v=u := Subtype.ext h
    simp [he,relate]
  have he : v≠u := fun hh => h (congrArg Subtype.val hh)
  simp [he,h,relate]

def pairFee (q : ℕ) := readFee q+toll q+32

def collect (W : Wire) (s : Seats m q) (R : Routing q) :
    (l : List (Pos s)) →
      EF' (fillLinks (W:=W) s.spec R.spec l) (relate s) (pairFee q) 1
  | [] => (EF'.ret (view:=relate s) (Memo.empty _ _)).relabel (by
    rw [fillLinks]
    congr 1
    funext u; simp [relate])
  | u::l =>
    let e := readAt W s R u
    e.offset (out:=relate s) (c:=pairFee q) (b:=1) (r:=1+toll q+1)
      (f:=fun (x : Ends m) => (fillLinks (W:=W) s.spec R.spec l).map fun p => Function.update p u x.r)
      (fun (x : Ends m) => (collect W s R l).mapRun (out:=relate s)
        (f:=fun p => Function.update p u x.r)
        (fun p => p.put u.val x.r) (fun p => p.put_cost u.val x.r)
        (fun p => relate_put s p u x.r))
      (retrieve_paid _ _ _ _) (by unfold pairFee;omega) (by unfold pairFee;omega)

noncomputable def peers (s : Seats m q) (x : List (Pos s) × Peers m q) :=
  (x.1,relate s x.2)

def linksFee (m q : ℕ) := pairFee q + fee m q + 4

def resolve (W : Wire) (s : Seats m q) (R : Routing q) :
    EF' (links (W:=W) s.spec R.spec) (peers s) (linksFee m q) 8 := by
  let f := (visitList (LinkState q W) s).mono (d:=linksFee m q) (by unfold linksFee;omega) le_rfl
  refine f.bind (b:=2) (out:=peers s)
    (f:=fun l => (fillLinks s.spec R.spec l).map fun p => (l,p)) (fun l => ?_)
  let g := (collect W s R l).mono (d:=linksFee m q) (by unfold linksFee;omega) le_rfl
  exact g.map (out:=peers s) (f:=fun p => (l,p)) (fun p => (l,p)) (fun _ => rfl)

end Rank2.OnlineLocal.Assign
