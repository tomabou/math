import GMP.Thresholds.Sites
import GMP.Evolution.Writer

/-! # The edit path with a variable number of dates -/

namespace GMP.Records
open GMP.Cost GMP.Panels GMP.Queries
variable {E : Type} {q : E} {T : Tables} {d : Dispatch.Advance}
variable (send : Editor E)

theorem calendar_wait (no : (send.run (q,d)).1.2.1 = false) (n m k b t : ℕ) (ids : Array ℕ)
    (T : Tables) (D : Tour.History.Data) :
    let out := send.run (q,d)
    (writer send).run (Thresholds.status n m k b t (q,T) ids D,d) =
      ((Thresholds.status n m k b t (out.1.1,T) out.1.2.2 D,false),out.2+2) := by
  simp only [writer,update,Thresholds.status,Tracks.atDate,Cost.bind,branch,frame,ret,no,
    Bool.false_eq_true,ite_false]

theorem calendar_finish (yes : (send.run (q,d)).1.2.1 = true) (n m k b t : ℕ) (ids : Array ℕ)
    (T : Tables) (D : Tour.History.Data) :
    let out := send.run (q,d)
    let commit := Tracks.commit (D,out.1.2.2)
    (writer send).run (Thresholds.status n m k b t (q,T) ids D,d) =
      ((Thresholds.status n m k b t (out.1.1,T) commit.1.1 commit.1.2,true),out.2+(commit.2+1)+1) := by
  simp only [writer,update,Thresholds.status,Tracks.atDate,Cost.bind,branch,frame,ret,yes,ite_true,
    Nat.zero_add]

end GMP.Records

