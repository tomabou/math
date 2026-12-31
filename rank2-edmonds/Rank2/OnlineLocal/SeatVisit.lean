import Rank2.OnlineLocal.SeatPacket
import Rank2.OnlineLocal.Survey
import Rank2.Internal.SeatPartner

/-! Read occupied coordinates and retain the proof of occupancy
as an erased component of each position. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal.Assign
open Online Local Local.Layout.Seat Large
variable {m q : ℕ} {W : Wire}

abbrev Pos (s : Seats m q) := Position s.spec

theorem visit_paid (W : Wire) (s : Layout m q) (l : List (Line q)) :
    Online.Must (visit (W:=W) s l) l.length := by
  induction l with
  | nil => exact Online.Must.zero _
  | cons i l ih => exact (ih.map (useSlot s i)).test ih

def keep (s : Seats m q) (i : Line q) (l : List (Pos s)) : Run (List (Pos s)) :=
  let r := s.get i.1
  let x : List (Pos s) := if h : r.val.isSome then
    ⟨i,by simpa only [r,s.get_val] using h⟩::l else l
  ⟨x,r.work+16,r.peak⟩

theorem keep_val (s : Seats m q) (i : Line q) (l : List (Pos s)) :
    (keep s i l).val = useSlot s.spec i l := by
  simp only [keep,useSlot,s.get_val]
  rfl

theorem keep_cost (s : Seats m q) (i : Line q) (l : List (Pos s)) :
    Charge (keep s i l) (price q+36) :=
  ⟨Nat.add_le_add_right (s.get_cost _).work _,(s.get_cost _).peak⟩

def positions (W : Wire) (s : Seats m q) :
    (l : List (Line q)) → EF (visit (W:=W) s.spec l) (fee m q+1) 1
  | [] => EF.ret []
  | i::l =>
    let h := EC.le (EC.number 1 (by unfold fee;omega)) (occupied W s i.1) (by unfold fee;omega)
    (EF'.test h
      (fun _ => (positions W s l).mapRun (out:=id) (f:=useSlot s.spec i)
        (keep s i) (keep_cost s i) (keep_val s i))
      (fun _ => positions W s l) (by unfold fee;omega)).pad

def visitList (W : Wire) (s : Seats m q) :
    EF (Layout.Seat.list (W:=W) s.spec) (fee m q+4) 5 := by
  let l := Listing.make (I:=Line q) ()
  have h : Survey l (Fintype.card (Line q)) 3 := Survey.listing (Line q)
  let a := positions W s l.val
  have hp := (visit_paid W s.spec l.val).pays
  rw [Listing.length] at hp
  let r := EF'.fund l h a hp
  exact r.relabel (by rw [Listing.order];rfl)

def origin (s : Seats m q) (u : Pos s) : Run (Line m) :=
  let r := s.get u.val.1
  ⟨(r.val.get (by simpa only [r,s.get_val] using u.property),u.val.2),r.work+16,r.peak⟩

theorem origin_val (s : Seats m q) (u : Pos s) :
    (origin s u).val = source s.spec u := by simp only [origin,source,s.get_val]

theorem origin_cost (s : Seats m q) (u : Pos s) :
    Charge (origin s u) (price q + 36) :=
  ⟨Nat.add_le_add_right (s.get_cost _).work _,(s.get_cost _).peak⟩

end Rank2.OnlineLocal.Assign
